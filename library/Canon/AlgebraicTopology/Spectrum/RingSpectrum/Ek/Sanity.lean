import Canon.AlgebraicTopology.Spectrum.RingSpectrum.Ek
import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Action
import Canon.Lemmas.ComplementaryLemmas.LittleCubesTower.Commutativity
import Canon.Lemmas.ComplementaryLemmas.LittleCubesTower.Tower

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet.EkSanity

/-- A vertex lies in `largestWith _ 0 R` iff it satisfies `R`. -/
theorem mem_largestWith_zero_iff {X : SSet.{u}} {R : X _⦋0⦌ → Prop} (x : X _⦋0⦌) :
    x ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) ↔ R x := by
  constructor
  · intro hx
    simp only [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion,
      Set.mem_sUnion] at hx
    obtain ⟨_, ⟨B, hB, rfl⟩, hxB⟩ := hx
    exact hB x hxB
  · intro hx
    have hle : Subcomplex.ofSimplex x ≤ Subcomplex.largestWith X 0 R := by
      refine le_sSup fun s hs => ?_
      rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
      obtain ⟨g, rfl⟩ := hs
      obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      simp only [op_id, Functor.map_id_apply]
      exact hx
    exact hle _ (Subcomplex.mem_ofSimplex_obj x)

/-- A vertex of `Fun_S(A, C)` names a functor over `S`. -/
theorem toHom_comp {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Restriction along `g` precomposes the named functor with `g`. -/
theorem toHom_restrict {A A' C S : SSet.{u}} {f : A ⟶ S} {f' : A' ⟶ S}
    {IA : A _⦋1⦌ → Prop} {IA' : A' _⦋1⦌ → Prop} {IC : C _⦋1⦌ → Prop} (q : C ⟶ S) (g : A' ⟶ A)
    (hg : g ≫ f = f') (hi : ∀ e, IA' e → IA (g.app _ e))
    (v : (edgePreservingFunctors f q IA IC : SSet.{u}) _⦋0⦌) :
    relativeFunctorSpace.toHom ((edgePreservingFunctors.restrict q g hg hi).app _ v).1 =
      g ≫ relativeFunctorSpace.toHom v.1 := by
  have hy : ∀ {X Y : SSet.{u}} (F : X ⟶ Y) (x : X _⦋0⦌),
      yonedaEquiv.symm (F.app _ x) = yonedaEquiv.symm x ≫ F := fun F x => by
    rw [Equiv.symm_apply_eq, yonedaEquiv_comp, Equiv.apply_symm_apply]
  change relativeFunctorSpace.toHom
    ((pullback.lift (pullback.fst _ _ ≫ (pre g).app C) (pullback.snd _ _) _).app _ v.1) = _
  simp only [relativeFunctorSpace.toHom, homOfVertex, hy, Category.assoc, pullback.lift_fst]
  rw [← Category.assoc (yonedaEquiv.symm _) (pullback.fst _ _), uncurry_pre_app,
    ← Category.assoc, show lift (𝟙 A') (stdSimplex.isTerminalObj₀.from A') ≫ g ▷ Δ[0] =
      g ≫ lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) from
      CartesianMonoidalCategory.hom_ext _ _ (by
        simp only [lift_whiskerRight, Category.id_comp, lift_fst, comp_lift,
          Category.comp_id, IsTerminal.comp_from])
        (stdSimplex.isTerminalObj₀.hom_ext _ _),
    Category.assoc]

variable (T : LittleCubesTower.{u + 1}) (Sp : SmashProductSpectra.{u})

/-- An `E_k`-ring is exactly a functor `E_k^⊗ → Sp^⊗` over `N(Fin∗)` carrying inert edges to
inert edges (`Alg_{E_k}(Sp)`, HA 2.1.2.7). -/
theorem exists_ekRing_iff {k : ℕ∞} (v : (relativeFunctorSpace (T.ekProj k) Sp.proj) _⦋0⦌) :
    (∃ R : (ekRings T Sp k) _⦋0⦌, R.1 = v) ↔
      ∀ e, IsInertOver (T.ekProj k) e →
        IsInertOver Sp.proj ((relativeFunctorSpace.toHom v).app _ e) := by
  constructor
  · rintro ⟨R, rfl⟩
    exact (mem_largestWith_zero_iff R.1).1 R.2
  · intro h
    exact ⟨⟨v, (mem_largestWith_zero_iff v).2 h⟩, rfl⟩

/-- Test (`k = 1`): an `E_1`-ring restricted along `s : Assoc^⊗ → E_1^⊗` is an associative algebra
object of `Sp^⊗`. -/
theorem ekRing_one_isAssociativeAlgebra (R : (ekRings T Sp (1 : ℕ)) _⦋0⦌) :
    IsAssociativeAlgebra Sp.proj (T.assSection ≫ relativeFunctorSpace.toHom R.1) :=
  ⟨(Category.assoc _ _ _).trans ((congrArg (fun φ : T.operad 1 ⟶ finPointedNerve.{u + 1} =>
      T.assSection ≫ φ) (toHom_comp R.1)).trans T.assSection_proj),
    fun e he => (mem_largestWith_zero_iff R.1).1 R.2 _ (T.assSection_inert e he)⟩

/-- Degenerate case `k = ∞`: an `E_∞`-ring is a section of `Sp^⊗ → N(Fin∗) = Comm^⊗`. -/
theorem eInfinityRing_isSection (R : (ekRings T Sp ⊤) _⦋0⦌) :
    relativeFunctorSpace.toHom R.1 ≫ Sp.proj = 𝟙 finPointedNerve.{u + 1} :=
  toHom_comp R.1

/-- The forgetful functor `Alg^{(k)} → Alg^{(k')}` is precomposition with `E_{k'}^⊗ → E_k^⊗`. -/
theorem toHom_forget {k' k : ℕ∞} (h : k' ≤ k) (R : (ekRings T Sp k) _⦋0⦌) :
    relativeFunctorSpace.toHom ((ekRings.forget T Sp h).app _ R).1 =
      (T.ekMap h).1 ≫ relativeFunctorSpace.toHom R.1 :=
  toHom_restrict _ _ _ _ R

/-- `E_k^⊗ → E_k^⊗` is the identity. -/
theorem ekMap_refl (k : ℕ∞) : (T.ekMap (le_refl k)).1 = 𝟙 _ := by
  induction k using ENat.recTopCoe
  · rfl
  · exact T.incl_refl _

/-- The maps `E_{k''}^⊗ → E_{k'}^⊗ → E_k^⊗` compose. -/
theorem ekMap_comp {k'' k' k : ℕ∞} (h₁ : k'' ≤ k') (h₂ : k' ≤ k) :
    (T.ekMap h₁).1 ≫ (T.ekMap h₂).1 = (T.ekMap (h₁.trans h₂)).1 := by
  induction k using ENat.recTopCoe
  · exact (T.ekMap h₁).2.1
  · induction k' using ENat.recTopCoe
    · exact (ENat.natCast_ne_top _ (top_le_iff.1 h₂)).elim
    · induction k'' using ENat.recTopCoe
      · exact (ENat.natCast_ne_top _ (top_le_iff.1 h₁)).elim
      · exact T.incl_trans _ _

/-- Forgetting from `Alg^{(k)}` to itself does nothing. -/
theorem forget_refl (k : ℕ∞) (R : (ekRings T Sp k) _⦋0⦌) :
    relativeFunctorSpace.toHom ((ekRings.forget T Sp (le_refl k)).app _ R).1 =
      relativeFunctorSpace.toHom R.1 := by
  rw [toHom_forget, ekMap_refl, Category.id_comp]

/-- The forgetful functors compose: `Alg^{(k)} → Alg^{(k')} → Alg^{(k'')}` is the forgetful
functor `Alg^{(k)} → Alg^{(k'')}`. -/
theorem forget_comp {k'' k' k : ℕ∞} (h₁ : k'' ≤ k') (h₂ : k' ≤ k) (R : (ekRings T Sp k) _⦋0⦌) :
    relativeFunctorSpace.toHom
        ((ekRings.forget T Sp h₁).app _ ((ekRings.forget T Sp h₂).app _ R)).1 =
      relativeFunctorSpace.toHom ((ekRings.forget T Sp (h₁.trans h₂)).app _ R).1 := by
  rw [toHom_forget, toHom_forget, toHom_forget, ← Category.assoc, ekMap_comp]

/-- `θ(A)` is `A` restricted along `s`. -/
theorem toHom_assocAlgebra {C : SSet.{u + 1}} (q : C ⟶ finPointedNerve.{u + 1})
    (A : (operadAlgebras (T.proj 1) q : SSet.{u + 1}) _⦋0⦌) :
    relativeFunctorSpace.toHom ((T.assocAlgebra q).app _ A).1 =
      T.assSection ≫ relativeFunctorSpace.toHom A.1 :=
  toHom_restrict _ _ _ _ A

/-- `θ(A)` is an associative algebra object of `C^⊗` (`IsAssociativeAlgebra`). -/
theorem assocAlgebra_isAssociativeAlgebra {C : SSet.{u + 1}} (q : C ⟶ finPointedNerve.{u + 1})
    (A : (operadAlgebras (T.proj 1) q : SSet.{u + 1}) _⦋0⦌) :
    IsAssociativeAlgebra q (relativeFunctorSpace.toHom ((T.assocAlgebra q).app _ A).1) :=
  ⟨toHom_comp _, (mem_largestWith_zero_iff _).1 ((T.assocAlgebra q).app _ A).2⟩

/-- `θ` is left inverse to restriction along `q : E_1^⊗ → Assoc^⊗`: `θ(B ∘ q) = B`. -/
theorem assocAlgebra_of_toAss {C : SSet.{u + 1}} (q : C ⟶ finPointedNerve.{u + 1})
    (A : (operadAlgebras (T.proj 1) q : SSet.{u + 1}) _⦋0⦌) (B : assNerve.{u + 1} ⟶ C)
    (hA : relativeFunctorSpace.toHom A.1 = T.toAss ≫ B) :
    relativeFunctorSpace.toHom ((T.assocAlgebra q).app _ A).1 = B := by
  rw [toHom_assocAlgebra, hA, ← Category.assoc, T.assSection_toAss, Category.id_comp]

/-- The discrete simplicial set on `Bool` (two points, no non-degenerate edges). -/
abbrev boolSSet : SSet.{0} := (Functor.const _).obj Bool

/-- Degenerate case: the levels of the zero spectrum (all `Δ[0]`) are discrete. -/
theorem isDiscreteLevels_point : IsDiscreteLevels (fun _ : ℤ => (Δ[0] : SSet.{0})) := by
  refine ⟨fun n x f => ⟨⟨stdSimplex.isTerminalObj₀.from _,
      stdSimplex.isTerminalObj₀.hom_ext _ _, stdSimplex.isTerminalObj₀.hom_ext _ _,
      fun _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _,
      fun _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩,
    fun m => ⟨fun a b => ?_⟩⟩
  obtain ⟨a, rfl⟩ := π₀.mk_surjective a
  obtain ⟨b, rfl⟩ := π₀.mk_surjective b
  exact congrArg _ (yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- Non-instance: levels with `E(1, 1)` having two components (`π_{-1} ≠ 0`) are not discrete. -/
theorem not_isDiscreteLevels_bool : ¬ IsDiscreteLevels (fun _ : ℤ => boolSSet) := by
  rintro ⟨-, h⟩
  have hf : ∀ ⦃x₀ x₁ : boolSSet _⦋0⦌⦄ (_ : boolSSet.Edge x₀ x₁), (fun b : Bool => b) x₀ = x₁ :=
    fun _ _ e => e.src_eq.symm.trans e.tgt_eq
  have := congrArg (π₀.lift (X := boolSSet) (fun b : Bool => b) hf)
    (@Subsingleton.elim _ (h 0) (π₀.mk true) (π₀.mk false))
  rw [π₀.lift_mk, π₀.lift_mk] at this
  exact absurd this (by decide)

/-- The one-object groupoid `B(ℤ/2)`. -/
abbrev bZModTwo : Type := SingleObj (Multiplicative (ZMod 2))

/-- Levels with `E(0, 0) = N(B(ℤ/2))` (`π_1 = ℤ/2`) and `E(i, i) = Δ[0]` otherwise. -/
def zmodTwoLevels (i : ℤ) : SSet.{0} := if i = 0 then nerve bZModTwo else Δ[0]

/-- The loop at the vertex of `N(B(ℤ/2))` given by the generator of `ℤ/2`. -/
def zmodTwoLoop : (nerve bZModTwo).PtSimplex 1 (ComposableArrows.mk₀ (SingleObj.star _)) where
  map := yonedaEquiv.symm (ComposableArrows.mk₁
    (show SingleObj.star _ ⟶ SingleObj.star _ from Multiplicative.ofAdd (1 : ZMod 2)))
  comm := boundary.hom_ext fun _ => yonedaEquiv.injective (ComposableArrows.ext₀ rfl)

/-- Non-instance: levels whose `E(0, 0)` has `π_1 ≠ 0` (the nerve of `B(ℤ/2)`), all other levels
points, are not discrete. -/
theorem not_isDiscreteLevels_zmodTwo : ¬ IsDiscreteLevels zmodTwoLevels := by
  rintro ⟨h, -⟩
  obtain ⟨r⟩ := h 0 (ComposableArrows.mk₀ (SingleObj.star _)) zmodTwoLoop
  let σ : ComposableArrows bZModTwo 2 := yonedaEquiv r.map
  have h₀ := congrArg yonedaEquiv r.δ_castSucc_map
  have h₁ := congrArg yonedaEquiv r.δ_succ_map
  have h₂ := congrArg yonedaEquiv (r.δ_map_of_gt 2 (by decide))
  rw [stdSimplex.yonedaEquiv_δ_comp] at h₀ h₁ h₂
  have e₀ := congrArg (fun φ : ComposableArrows bZModTwo 1 =>
    (φ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) : Multiplicative (ZMod 2))) h₀
  have e₁ := congrArg (fun φ : ComposableArrows bZModTwo 1 =>
    (φ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) : Multiplicative (ZMod 2))) h₁
  have e₂ := congrArg (fun φ : ComposableArrows bZModTwo 1 =>
    (φ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) : Multiplicative (ZMod 2))) h₂
  have hc := σ.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    (homOfLE (by decide : (1 : Fin 3) ≤ 2))
  change σ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) = Multiplicative.ofAdd (1 : ZMod 2) at e₀
  change σ.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) = 𝟙 (SingleObj.star _) at e₁
  change σ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) = 𝟙 (SingleObj.star _) at e₂
  change σ.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) = σ.map (homOfLE _) ≫ σ.map (homOfLE _)
    at hc
  rw [e₁, e₂, e₀] at hc
  have h1 : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 * 1 := hc
  exact absurd h1 (by decide)

/-- Forgetting from `Alg^{(k)}` to `Alg^{(k')}` does not change the underlying spectrum
(`E_{k'}^⊗ → E_k^⊗` carries the colour to the colour). -/
theorem underlyingSpectrum_forget {k' k : ℕ∞} (h : k' ≤ k) (R : (ekRings T Sp k) _⦋0⦌) :
    ekRings.underlyingSpectrum T Sp ((ekRings.forget T Sp h).app _ R) =
      ekRings.underlyingSpectrum T Sp R := by
  unfold ekRings.underlyingSpectrum
  have hc : (relativeFunctorSpace.toHom ((ekRings.forget T Sp h).app _ R).1).app _
      (@ENat.recTopCoe (fun k => (T.ekOperad k) _⦋0⦌) (finStarVertex 1) T.colour k') =
      (relativeFunctorSpace.toHom R.1).app _
        (@ENat.recTopCoe (fun k => (T.ekOperad k) _⦋0⦌) (finStarVertex 1) T.colour k) := by
    rw [toHom_forget, NatTrans.comp_app_apply]
    congr 1
    induction k using ENat.recTopCoe with
    | top =>
      induction k' using ENat.recTopCoe with
      | top => rfl
      | coe k' => exact T.colour_over k'
    | coe k =>
      induction k' using ENat.recTopCoe with
      | top => exact (ENat.natCast_ne_top _ (top_le_iff.1 h)).elim
      | coe k' =>
        apply T.colour_unique
        change ((T.incl (ENat.natCast_le_natCast.1 h) ≫ T.proj k).app _) (T.colour k') = _
        rw [T.incl_proj]
        exact T.colour_over k'
  simp only [hc]

/-- Discreteness is a property of the underlying spectrum: it is invariant under the forgetful
functor `Alg^{(k)} → Alg^{(k')}`. -/
theorem isDiscrete_forget_iff {k' k : ℕ∞} (h : k' ≤ k) (R : (ekRings T Sp k) _⦋0⦌) :
    ekRings.IsDiscrete T Sp ((ekRings.forget T Sp h).app _ R) ↔ ekRings.IsDiscrete T Sp R := by
  unfold ekRings.IsDiscrete
  rw [underlyingSpectrum_forget]

/-- `homOfVertex` turns `(pre g).app D` into precomposition with `g`. -/
theorem homOfVertex_pre {X X' D : SSet.{u}} (g : X' ⟶ X) (w : ((ihom X).obj D) _⦋0⦌) :
    homOfVertex (((pre g).app D).app _ w) = g ≫ homOfVertex w := by
  rw [homOfVertex, homOfVertex, ← SSet.yonedaEquiv_symm_comp, uncurry_pre_app, ← Category.assoc,
    show lift (𝟙 X') (stdSimplex.isTerminalObj₀.from X') ≫ g ▷ Δ[0] =
      g ≫ lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X) from
      CartesianMonoidalCategory.hom_ext _ _ (by
        simp only [lift_whiskerRight, Category.id_comp, lift_fst, comp_lift,
          Category.comp_id, IsTerminal.comp_from])
        (stdSimplex.isTerminalObj₀.hom_ext _ _),
    Category.assoc]

/-- A vertex of `Fun(X, D)` is the curried form of the functor it names. -/
theorem yonedaEquiv_curry_homOfVertex {X D : SSet.{u}} (w : ((ihom X).obj D) _⦋0⦌) :
    yonedaEquiv (curry (fst X Δ[0] ≫ homOfVertex w)) = w := by
  have h : fst X Δ[0] ≫ lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _
      (by simp only [Category.assoc, lift_fst, Category.comp_id, Category.id_comp])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [homOfVertex, ← Category.assoc, h, Category.id_comp, curry_uncurry, Equiv.apply_symm_apply]

/-- The functor named by the curried vertex of `F` is `F`. -/
theorem homOfVertex_yonedaEquiv_curry {X D : SSet.{u}} (F : X ⟶ D) :
    homOfVertex (yonedaEquiv (curry (fst X Δ[0] ≫ F))) = F := by
  rw [homOfVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- The image of a vertex `M'` of `Alg_{LM}(C)` in `Fun(Assoc^⊗, C)` names
`M' ∘ (Assoc^⊗ ⊆ LM^⊗)`. -/
theorem homOfVertex_restrictAss {C : SSet.{u + 1}} (q : C ⟶ finPointedNerve.{u + 1})
    (M' : (operadAlgebras lmProj q : SSet.{u + 1}) _⦋0⦌) :
    homOfVertex (((operadAlgebras lmProj q).ι ≫ pullback.fst _ _ ≫ (pre assToLM).app C).app _ M') =
      assToLM ≫ relativeFunctorSpace.toHom M'.1 := by
  change homOfVertex (((pre assToLM).app C).app _
    ((pullback.fst ((ihom lmNerve.{u + 1}).map q) _ : relativeFunctorSpace lmProj q ⟶ _).app _
      M'.1)) = _
  rw [homOfVertex_pre]
  rfl

/-- The image of a vertex `M` of a subcomplex `P` of `Fun_S(A, C)` in `Fun(A', C)`
(restriction along `g`) names `g ∘ M`. -/
theorem homOfVertex_restrict {A A' C S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (P : (relativeFunctorSpace f q).Subcomplex) (g : A' ⟶ A) (M : (P : SSet.{u}) _⦋0⦌) :
    homOfVertex ((P.ι ≫ pullback.fst _ _ ≫ (pre g).app C).app _ M) =
      g ≫ relativeFunctorSpace.toHom M.1 := by
  change homOfVertex (((pre g).app C).app _
    ((pullback.fst ((ihom A).map q) _ : relativeFunctorSpace f q ⟶ _).app _ M.1)) = _
  rw [homOfVertex_pre]
  rfl

/-- `M` restricts along `g` to the vertex of `B : A' ⟶ C` iff `g ∘ M = B`. -/
theorem restrict_eq_iff {A A' C S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (P : (relativeFunctorSpace f q).Subcomplex) (g : A' ⟶ A) (B : A' ⟶ C)
    (M : (P : SSet.{u}) _⦋0⦌) :
    (P.ι ≫ pullback.fst _ _ ≫ (pre g).app C).app _ M = yonedaEquiv (curry (fst A' Δ[0] ≫ B)) ↔
      g ≫ relativeFunctorSpace.toHom M.1 = B := by
  constructor
  · intro h
    have h' := congrArg homOfVertex h
    rwa [homOfVertex_restrict, homOfVertex_yonedaEquiv_curry] at h'
  · intro h
    refine (yonedaEquiv_curry_homOfVertex _).symm.trans ?_
    rw [homOfVertex_restrict, h]

/-- A vertex of the fibre of `F` over `y` lies over `y`. -/
theorem app_fiber_fst {X Y : SSet.{u}} (F : X ⟶ Y) (y : Y _⦋0⦌) (M : (fiber F y) _⦋0⦌) :
    F.app _ ((pullback.fst _ _ : fiber F y ⟶ X).app _ M) = y := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
    pullback.condition, ← Category.assoc, comp_const, SSet.yonedaEquiv_symm_zero]

/-- A vertex of `X` over `y` comes from the fibre of `F` over `y`. -/
theorem exists_fiber_of_app {X Y : SSet.{u}} (F : X ⟶ Y) (y : Y _⦋0⦌) (M' : X _⦋0⦌)
    (h : F.app _ M' = y) :
    ∃ M : (fiber F y) _⦋0⦌, (pullback.fst _ _ : fiber F y ⟶ X).app _ M = M' := by
  refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm M') (𝟙 Δ[0]) ?_), ?_⟩
  · rw [SSet.yonedaEquiv_symm_comp, h, Category.id_comp, SSet.yonedaEquiv_symm_zero]
  · apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, pullback.lift_fst]

/-- The fibre condition of `LMod_A(C)`: a vertex `M'` of `Alg_{LM}(C)` lies over `θ(A)` iff it
restricts along `Assoc^⊗ ⊆ LM^⊗` to `θ(A) = A ∘ s`. -/
theorem restrictAss_eq_iff {C : SSet.{u + 1}} (q : C ⟶ finPointedNerve.{u + 1})
    (A : (operadAlgebras (T.proj 1) q : SSet.{u + 1}) _⦋0⦌)
    (M' : (operadAlgebras lmProj q : SSet.{u + 1}) _⦋0⦌) :
    ((operadAlgebras lmProj q).ι ≫ pullback.fst _ _ ≫ (pre assToLM).app C).app _ M' =
        yonedaEquiv (curry (fst assNerve.{u + 1} Δ[0] ≫
          relativeFunctorSpace.toHom ((T.assocAlgebra q).app _ A).1)) ↔
      assToLM ≫ relativeFunctorSpace.toHom M'.1 =
        T.assSection ≫ relativeFunctorSpace.toHom A.1 := by
  rw [toHom_assocAlgebra]
  constructor
  · intro h
    have h' := congrArg homOfVertex h
    rwa [homOfVertex_restrictAss, homOfVertex_yonedaEquiv_curry] at h'
  · intro h
    refine (yonedaEquiv_curry_homOfVertex _).symm.trans ?_
    rw [homOfVertex_restrictAss, h]

/-- `LMod_A(C) = LMod_{θ(A)}(C)`: every vertex `M` restricts along `Assoc^⊗ ⊆ LM^⊗` to
`θ(A) = A ∘ s` (HA 4.2.1.13, Notation 7.1.1.1). -/
theorem leftModules_restrict {C : SSet.{u + 1}} (q : C ⟶ finPointedNerve.{u + 1})
    (A : (operadAlgebras (T.proj 1) q : SSet.{u + 1}) _⦋0⦌)
    (M : (T.leftModules q A) _⦋0⦌) :
    assToLM ≫ relativeFunctorSpace.toHom
      ((pullback.fst _ _ : T.leftModules q A ⟶ (operadAlgebras lmProj q : SSet)).app _ M).1 =
      T.assSection ≫ relativeFunctorSpace.toHom A.1 := by
  refine (restrictAss_eq_iff T q A _).1 (SSet.yonedaEquiv.symm.injective ?_)
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
    pullback.condition, ← Category.assoc, comp_const, SSet.yonedaEquiv_symm_zero]

/-- Converse of `leftModules_restrict`: a left module object `M'` of `Alg_{LM}(C)` restricting
along `Assoc^⊗ ⊆ LM^⊗` to `θ(A) = A ∘ s` is a vertex of `LMod_A(C)`. -/
theorem exists_leftModules_of_restrict {C : SSet.{u + 1}} (q : C ⟶ finPointedNerve.{u + 1})
    (A : (operadAlgebras (T.proj 1) q : SSet.{u + 1}) _⦋0⦌)
    (M' : (operadAlgebras lmProj q : SSet.{u + 1}) _⦋0⦌)
    (h : assToLM ≫ relativeFunctorSpace.toHom M'.1 =
      T.assSection ≫ relativeFunctorSpace.toHom A.1) :
    ∃ M : (T.leftModules q A) _⦋0⦌,
      (pullback.fst _ _ : T.leftModules q A ⟶ (operadAlgebras lmProj q : SSet)).app _ M = M' := by
  have hw := (restrictAss_eq_iff T q A M').2 h
  refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm M') (𝟙 Δ[0]) ?_), ?_⟩
  · rw [SSet.yonedaEquiv_symm_comp, hw, Category.id_comp, SSet.yonedaEquiv_symm_zero]
  · apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, pullback.lift_fst]

/-- `RMod_A(C) = RMod_{θ(A)}(C)`: every vertex `M` restricts along `Assoc^⊗ ⊆ RM^⊗` to
`θ(A) = A ∘ s` (HA Notation 7.1.1.1, 7.1.2.5). -/
theorem rightModules_restrict {C : SSet.{u + 1}} (q : C ⟶ finPointedNerve.{u + 1})
    (A : (operadAlgebras (T.proj 1) q : SSet.{u + 1}) _⦋0⦌)
    (M : (T.rightModules q A) _⦋0⦌) :
    (assReverse ≫ assToLM) ≫ relativeFunctorSpace.toHom
      ((pullback.fst _ _ : T.rightModules q A ⟶ _).app _ M).1 =
      T.assSection ≫ relativeFunctorSpace.toHom A.1 := by
  rw [← toHom_assocAlgebra]
  exact (restrict_eq_iff _ _ _ _).1 (app_fiber_fst _ _ M)

/-- Converse of `rightModules_restrict`: an inert-preserving `M' : RM^⊗ → C^⊗` over `E_1^⊗`
(through `s`) restricting along `Assoc^⊗ ⊆ RM^⊗` to `θ(A) = A ∘ s` is a vertex of `RMod_A(C)`. -/
theorem exists_rightModules_of_restrict {C : SSet.{u + 1}} (q : C ⟶ finPointedNerve.{u + 1})
    (A : (operadAlgebras (T.proj 1) q : SSet.{u + 1}) _⦋0⦌)
    (M' : (edgePreservingFunctors (lmToAss ≫ T.assSection ≫ T.proj 1) q (IsInertOver lmProj)
      (IsInertOver (q ≫ 𝟙 finPointedNerve.{u + 1})) : SSet.{u + 1}) _⦋0⦌)
    (h : (assReverse ≫ assToLM) ≫ relativeFunctorSpace.toHom M'.1 =
      T.assSection ≫ relativeFunctorSpace.toHom A.1) :
    ∃ M : (T.rightModules q A) _⦋0⦌,
      (pullback.fst _ _ : T.rightModules q A ⟶ _).app _ M = M' := by
  rw [← toHom_assocAlgebra] at h
  exact exists_fiber_of_app _ _ M' ((restrict_eq_iff _ _ _ _).2 h)

/-- `σ ∘ σ = id` on `Assoc^⊗` (HA Remark 4.1.1.7). -/
theorem ass_reverse_comp_reverse : Ass.reverse ⋙ Ass.reverse = 𝟭 Assoc :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => Ass.Hom.ext rfl (funext fun k => by
    show (f.fibre k).reverse.reverse = ([k].flatMap f.fibre).flatMap fun j => [j]
    rw [List.reverse_reverse]
    exact ((List.flatMap_singleton' _).trans (List.flatMap_singleton _ _)).symm)

/-- `σ ∘ σ = id` on `N(Assoc^⊗)`: `assReverse` is an involution. -/
theorem assReverse_comp_assReverse : assReverse.{u} ≫ assReverse.{u} = 𝟙 _ := by
  change uliftFunctor.map (nerveMap (Ass.reverse ⋙ Ass.reverse)) = _
  rw [ass_reverse_comp_reverse]
  rfl

/-- `σ` lies over `N(Fin∗)`: `assReverse ≫ assProj = assProj`. -/
theorem assReverse_comp_assProj : assReverse.{u} ≫ assProj.{u} = assProj := rfl

/-- `LM^⊗ → Assoc^⊗ → N(Fin∗)` is the structure map of `LM^⊗` (by definition of `lmProj`). -/
theorem lmToAss_comp_assProj : lmToAss.{u} ≫ assProj.{u} = lmProj := rfl

/-- The dictionary `RM^⊗ ≅ LM^⊗` (HA Variant 4.2.1.36 against Notation 4.2.1.6): mutually inverse
functors reversing the fibre orders over `Assoc^⊗` and carrying `Assoc^⊗ ⊆ RM^⊗` to
`σ ⋙ (Assoc^⊗ ⊆ LM^⊗)`. -/
theorem rm_iso_lm : ∃ (F : RM ⥤ LM) (G : LM ⥤ RM), F ⋙ G = 𝟭 RM ∧ G ⋙ F = 𝟭 LM ∧
    F ⋙ LM.toAss = RM.toAss ⋙ Ass.reverse ∧ Ass.toRM ⋙ F = Ass.reverse ⋙ Ass.toLM := by
  let F : RM ⥤ LM :=
    { obj := fun x => x.toLM
      map := fun {x y} f => ⟨Ass.reverse.map f.toAss, fun j => by
        obtain ⟨g, hg⟩ := f.reverse_mem
        exact hg ▸ g.coloring j⟩
      map_id := fun x => LM.Hom.ext (Ass.reverse.map_id (show Assoc from x.n))
      map_comp := fun f g => LM.Hom.ext (Ass.reverse.map_comp f.toAss g.toAss) }
  let G : LM ⥤ RM :=
    { obj := fun y => ⟨y.n, y.col⟩
      map := fun {x y} g => ⟨Ass.reverse.map g.toAss,
        ⟨g, Ass.Hom.ext rfl (funext fun j => (List.reverse_reverse _).symm)⟩⟩
      map_id := fun y => RM.Hom.ext (Ass.reverse.map_id (show Assoc from y.n))
      map_comp := fun f g => RM.Hom.ext (Ass.reverse.map_comp f.toAss g.toAss) }
  refine ⟨F, G, ?_, ?_, ?_, ?_⟩
  · refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => ?_
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    exact RM.Hom.ext (Ass.Hom.ext rfl (funext fun j => List.reverse_reverse _))
  · refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => ?_
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    exact LM.Hom.ext (Ass.Hom.ext rfl (funext fun j => List.reverse_reverse _))
  · exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  · exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The dictionary on nerves: `N(RM^⊗) ≅ N(LM^⊗)` over `N(Fin∗)`, reversing the orders over
`N(Assoc^⊗)` and carrying `Assoc^⊗ ⊆ RM^⊗` to `assReverse ≫ assToLM`. -/
theorem rmNerve_iso_lmNerve : ∃ e : rmNerve.{u} ≅ lmNerve.{u}, e.hom ≫ lmProj = rmProj ∧
    e.hom ≫ lmToAss = uliftFunctor.map (nerveMap RM.toAss) ≫ assReverse ∧
    assToRM ≫ e.hom = assReverse ≫ assToLM := by
  obtain ⟨F, G, hFG, hGF, hF, hA⟩ := rm_iso_lm
  have h2 : uliftFunctor.{u}.map (nerveMap F) ≫ lmToAss =
      uliftFunctor.map (nerveMap RM.toAss) ≫ assReverse := by
    change uliftFunctor.map (nerveMap (F ⋙ LM.toAss)) =
      uliftFunctor.map (nerveMap (RM.toAss ⋙ Ass.reverse))
    rw [hF]
  refine ⟨{ hom := uliftFunctor.map (nerveMap F), inv := uliftFunctor.map (nerveMap G)
            hom_inv_id := ?_, inv_hom_id := ?_ }, ?_, h2, ?_⟩
  · change uliftFunctor.map (nerveMap (F ⋙ G)) = _
    rw [hFG]
    rfl
  · change uliftFunctor.map (nerveMap (G ⋙ F)) = _
    rw [hGF]
    rfl
  · change uliftFunctor.map (nerveMap F) ≫ lmToAss ≫ assProj = _
    rw [← Category.assoc, h2, Category.assoc, assReverse_comp_assProj]
    rfl
  · change uliftFunctor.map (nerveMap (Ass.toRM ⋙ F)) =
      uliftFunctor.map (nerveMap (Ass.reverse ⋙ Ass.toLM))
    rw [hA]

/-- For an involution `P`, the fibre of `φ ≫ P` over `y` is the fibre of `φ` over `P y`,
over the same source. -/
theorem fiber_comp_involution {X Y : SSet.{u}} (φ : X ⟶ Y) (P : Y ⟶ Y) (hP : P ≫ P = 𝟙 Y)
    (y : Y _⦋0⦌) :
    ∃ e : fiber (φ ≫ P) y ≅ fiber φ (P.app _ y), e.hom ≫ pullback.fst _ _ = pullback.fst _ _ := by
  have h1 : pullback.fst (φ ≫ P) (const (X := Δ[0]) y) ≫ φ =
      pullback.snd _ _ ≫ const (P.app _ y) := by
    rw [← const_comp, ← Category.assoc, ← pullback.condition]
    simp only [Category.assoc, hP, Category.comp_id]
  have h2 : pullback.fst φ (const (X := Δ[0]) (P.app _ y)) ≫ φ ≫ P =
      pullback.snd _ _ ≫ const y := by
    rw [← Category.assoc, pullback.condition, ← const_comp]
    simp only [Category.assoc, hP, Category.comp_id]
  exact ⟨{ hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _) h1
           inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _) h2
           hom_inv_id := pullback.hom_ext
             (by simp only [Category.assoc, pullback.lift_fst, Category.id_comp])
             (by simp only [Category.assoc, pullback.lift_snd, Category.id_comp])
           inv_hom_id := pullback.hom_ext
             (by simp only [Category.assoc, pullback.lift_fst, Category.id_comp])
             (by simp only [Category.assoc, pullback.lift_snd, Category.id_comp]) },
    pullback.lift_fst _ _ _⟩

/-- `RMod_A(C)` is `LMod` of the reversed algebra: the fibre over `θ(A)` of restriction along
`assReverse ≫ assToLM` is isomorphic, over the functors `LM^⊗ → C^⊗`, to the fibre over
`assReverse ≫ θ(A)` of restriction along `Assoc^⊗ ⊆ LM^⊗` (HA Notation 7.1.1.1). -/
theorem rightModules_iso_reversed {C : SSet.{u + 1}} (q : C ⟶ finPointedNerve.{u + 1})
    (A : (operadAlgebras (T.proj 1) q : SSet.{u + 1}) _⦋0⦌) :
    ∃ e : T.rightModules q A ≅
      fiber ((edgePreservingFunctors (lmToAss ≫ T.assSection ≫ T.proj 1) q (IsInertOver lmProj)
        (IsInertOver (q ≫ 𝟙 finPointedNerve.{u + 1}))).ι ≫ pullback.fst _ _ ≫
          (pre assToLM).app C)
        (yonedaEquiv (curry (fst assNerve.{u + 1} Δ[0] ≫
          assReverse ≫ T.assSection ≫ relativeFunctorSpace.toHom A.1))),
      e.hom ≫ pullback.fst _ _ = pullback.fst _ _ := by
  have hP : (pre assReverse.{u + 1}).app C ≫ (pre assReverse.{u + 1}).app C = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← pre_map, assReverse_comp_assReverse, pre_id]
    rfl
  have hy : ((pre assReverse.{u + 1}).app C).app _ (yonedaEquiv (curry (fst assNerve.{u + 1} Δ[0] ≫
      T.assSection ≫ relativeFunctorSpace.toHom A.1))) =
      yonedaEquiv (curry (fst assNerve.{u + 1} Δ[0] ≫
        assReverse ≫ T.assSection ≫ relativeFunctorSpace.toHom A.1)) := by
    rw [← yonedaEquiv_comp]
    congr 1
  have key := fiber_comp_involution ((edgePreservingFunctors (lmToAss ≫ T.assSection ≫ T.proj 1)
    q (IsInertOver lmProj) (IsInertOver (q ≫ 𝟙 finPointedNerve.{u + 1}))).ι ≫ pullback.fst _ _ ≫
      (pre assToLM).app C) _ hP (yonedaEquiv (curry (fst assNerve.{u + 1} Δ[0] ≫
        T.assSection ≫ relativeFunctorSpace.toHom A.1)))
  rw [hy] at key
  rw [Category.assoc, Category.assoc, ← NatTrans.comp_app, ← pre_map] at key
  unfold LittleCubesTower.rightModules operadRightModules
  rw [toHom_assocAlgebra]
  exact key

/-- Read on `RM^⊗` through the dictionary, every vertex `M` of `RMod_A(C)` restricts to
`θ(A) = A ∘ s` along `Assoc^⊗ ⊆ RM^⊗` (HA Variant 4.2.1.36, Notation 7.1.1.1). -/
theorem rightModules_restrict_rm {C : SSet.{u + 1}} (q : C ⟶ finPointedNerve.{u + 1})
    (A : (operadAlgebras (T.proj 1) q : SSet.{u + 1}) _⦋0⦌) :
    ∃ e : rmNerve.{u + 1} ≅ lmNerve.{u + 1}, e.hom ≫ lmProj = rmProj ∧
      ∀ M : (T.rightModules q A) _⦋0⦌, assToRM ≫ e.hom ≫ relativeFunctorSpace.toHom
        ((pullback.fst _ _ : T.rightModules q A ⟶ _).app _ M).1 =
        T.assSection ≫ relativeFunctorSpace.toHom A.1 := by
  obtain ⟨e, h1, -, h3⟩ := rmNerve_iso_lmNerve.{u + 1}
  exact ⟨e, h1, fun M => by rw [← Category.assoc, h3]; exact rightModules_restrict T q A M⟩

/-- `Mod_A = Mod^{E_∞}_A(Sp)`: every vertex `M` agrees with `A ∘ e₁` on the null arrows out of
`⟨1⟩` (HA §4.1.1, after Proposition 4.1.1.20; Notation 7.1.1.1). -/
theorem modules_restrict (A : (ekRings T Sp ⊤) _⦋0⦌) (M : (ekRings.modules T Sp A) _⦋0⦌) :
    (operadSemiInertArrowsToOne.null (𝟙 finPointedNerve.{u + 1}) (finStarVertex 1)).ι ≫
      relativeFunctorSpace.toHom ((pullback.fst _ _ : ekRings.modules T Sp A ⟶ _).app _ M).1 =
      (operadSemiInertArrowsToOne.null (𝟙 finPointedNerve.{u + 1}) (finStarVertex 1)).ι ≫
        operadSemiInertArrowsToOne.target _ _ ≫ relativeFunctorSpace.toHom A.1 :=
  (restrict_eq_iff _ _ _ _).1 (app_fiber_fst _ _ M)

/-- Converse of `modules_restrict`: an inert-preserving functor of `Mod^{E_∞}(Sp)_⟨1⟩` agreeing
with `A ∘ e₁` on the null arrows is a vertex of `Mod_A`. -/
theorem exists_modules_of_restrict (A : (ekRings T Sp ⊤) _⦋0⦌)
    (M' : (operadPremodules (𝟙 finPointedNerve.{u + 1}) (finStarVertex 1) Sp.proj :
      SSet.{u + 1}) _⦋0⦌)
    (h : (operadSemiInertArrowsToOne.null (𝟙 finPointedNerve.{u + 1}) (finStarVertex 1)).ι ≫
      relativeFunctorSpace.toHom M'.1 =
      (operadSemiInertArrowsToOne.null (𝟙 finPointedNerve.{u + 1}) (finStarVertex 1)).ι ≫
        operadSemiInertArrowsToOne.target _ _ ≫ relativeFunctorSpace.toHom A.1) :
    ∃ M : (ekRings.modules T Sp A) _⦋0⦌,
      (pullback.fst _ _ : ekRings.modules T Sp A ⟶ _).app _ M = M' :=
  exists_fiber_of_app _ _ M' ((restrict_eq_iff _ _ _ _).2 h)

end SSet.EkSanity

namespace ComplementaryLemmas.LittleCubesTower

open SSet

/-- The ∞-operads of little cubes form a tower. -/
theorem exists_littleCubesTower : ∃ T : SSet.LittleCubesTower.{u}, ∀ k,
    T.operad k = uliftFunctor.{u, 0}.obj (InfinityCat.LittleCubesOperad k) :=
  ⟨tower, fun _ => rfl⟩

/-- From the level two on the products are commutative up to homotopy: any two operations with two
inputs on one object are homotopic. -/
theorem exists_homotopy (T : SSet.LittleCubesTower.{u}) (k : ℕ) (e e' : (T.operad (k + 2)) _⦋1⦌)
    (he : IsMultimorphism (T.proj (k + 2)) e) (he' : IsMultimorphism (T.proj (k + 2)) e')
    (h : (T.proj (k + 2)).app _ ((T.operad (k + 2)).δ 1 e) = finStarVertex 2)
    (hee' : (T.operad (k + 2)).δ 1 e = (T.operad (k + 2)).δ 1 e') :
    ∃ s : (T.operad (k + 2)) _⦋2⦌, (T.operad (k + 2)).δ 2 s = e ∧ (T.operad (k + 2)).δ 1 s = e' ∧
      (T.operad (k + 2)).δ 0 s = (T.operad (k + 2)).σ 0 (T.colour (k + 2)) :=
  exists_two_simplex T he he' h hee'

/-- In the level one there are two products on one object that are not homotopic. -/
theorem exists_no_homotopy (T : SSet.LittleCubesTower.{u}) : ∃ e e' : (T.operad 1) _⦋1⦌,
    IsMultimorphism (T.proj 1) e ∧ IsMultimorphism (T.proj 1) e' ∧
    (T.proj 1).app _ ((T.operad 1).δ 1 e) = finStarVertex 2 ∧
    (T.operad 1).δ 1 e = (T.operad 1).δ 1 e' ∧ ∀ s, (T.operad 1).δ 2 s = e →
      (T.operad 1).δ 1 s = e' → (T.operad 1).δ 0 s ≠ (T.operad 1).σ 0 (T.colour 1) :=
  exists_not_two_simplex T

/-- Any two multiplications of an `E_k`-ring with `k ≥ 2` are homotopic. -/
theorem exists_homotopy_ekRings (T : SSet.LittleCubesTower.{u + 1}) (Sp : SmashProductSpectra.{u})
    (k : ℕ) (R : (ekRings T Sp (k + 2 : ℕ)) _⦋0⦌) {e e' : (T.operad (k + 2)) _⦋1⦌}
    (he : IsMultimorphism (T.proj (k + 2)) e) (he' : IsMultimorphism (T.proj (k + 2)) e')
    (h : (T.proj (k + 2)).app _ ((T.operad (k + 2)).δ 1 e) = finStarVertex 2)
    (hee' : (T.operad (k + 2)).δ 1 e = (T.operad (k + 2)).δ 1 e') :
    ∃ s : Sp.tensorCat _⦋2⦌,
      Sp.tensorCat.δ 2 s = (relativeFunctorSpace.toHom R.1).app _ e ∧
      Sp.tensorCat.δ 1 s = (relativeFunctorSpace.toHom R.1).app _ e' ∧
      Sp.tensorCat.δ 0 s = Sp.tensorCat.σ 0
        ((relativeFunctorSpace.toHom R.1).app _ (T.colour (k + 2))) := by
  obtain ⟨s, h₂, h₁, h₀⟩ := exists_two_simplex T he he' h hee'
  let F : T.operad (k + 2) ⟶ Sp.tensorCat := relativeFunctorSpace.toHom R.1
  exact ⟨F.app _ s, (δ_naturality_apply F 2 s).symm.trans (congrArg _ h₂),
    (δ_naturality_apply F 1 s).symm.trans (congrArg _ h₁), (δ_naturality_apply F 0 s).symm.trans
      ((congrArg _ h₀).trans (σ_naturality_apply F 0 _))⟩

end ComplementaryLemmas.LittleCubesTower
