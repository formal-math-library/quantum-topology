import Canon.Lemmas.CategoryTheory.AdjunctionHopfMonad.Fusion
import Canon.Lemmas.CategoryTheory.Monoidal.BaseChangeProjection
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Base change and the projection formula against a dualisable object

Let `n` have right dual `n'`.  A map `g r ⊗ n ⟶ c` is universal, as `g r ⊗ n` varies through the
maps into `r`, exactly when its transpose `g r ⟶ c ⊗ n'` exhibits `r` as the value of the right
adjoint of `g` at `c ⊗ n'`.  So base change followed by the projection formula also computes the
values of the right adjoints of the functors `g - ⊗ n` and `p - ⊗ q n` (Ben-Zvi–Francis–Nadler,
proof of Theorem 4.7), and likewise with the factors exchanged or with one side given by a
universal map out of an object rather than into it.

## Main results

* `CategoryTheory.Adjunction.exists_universal_pairing`: the universal maps exist.
* `CategoryTheory.Adjunction.isIso_of_universal_pairing_baseChange`,
  `CategoryTheory.Adjunction.isIso_of_universal_pairing_baseChange_right`: the comparison of
  their values is invertible.
* `CategoryTheory.Adjunction.isIso_of_universal_unit_baseChange`: the same when the dual enters
  through a map universal out of `p c`.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Adjunction

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B]
  {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C]
  {T : Type u₄} [Category.{v₄} T] [MonoidalCategory T]
  {g : A ⥤ C} {g' : C ⥤ A} (adjg : g ⊣ g') {f : A ⥤ B}
  {p : B ⥤ T} [p.Monoidal] {p' : T ⥤ B} (adjp : p ⊣ p') {q : C ⥤ T} [q.Monoidal]
  (e : f ⋙ p ⟶ g ⋙ q) {n n' : C}

omit [MonoidalCategory B] [MonoidalCategory T] in
include adjg in
/-- For an object with a dual, some map out of `g r ⊗ n` is universal, with `r` the value of the
right adjoint at `c ⊗ n'`. -/
theorem exists_universal_pairing [ExactPairing n n'] (c : C) :
    ∃ ε : g.obj (g'.obj (c ⊗ n')) ⊗ n ⟶ c,
      ∀ V, Function.Bijective fun z : V ⟶ g'.obj (c ⊗ n') => g.map z ▷ n ≫ ε := by
  refine ⟨(tensorRightHomEquiv _ _ _ _).symm (adjg.counit.app (c ⊗ n')), fun V => ?_⟩
  refine (congrArg Function.Bijective (funext fun z => ?_)).mp
    ((tensorRightHomEquiv (g.obj V) n n' c).symm.bijective.comp
      (adjg.homEquiv V (c ⊗ n')).symm.bijective)
  exact (congrArg _ (adjg.homEquiv_counit _ _ z)).trans (tensorRightHomEquiv_symm_naturality _ _)

/-- **Base change and the projection formula against a dualisable object.**  If `r` and `r'`
represent maps out of `g - ⊗ n` into `c` and out of `p - ⊗ q n` into `p x ⊗ q c`, the comparison
`x ⊗ f r ⟶ r'` is invertible when the exchange map at `c ⊗ n'` and the projection map are. -/
theorem isIso_of_universal_pairing_baseChange [ExactPairing n n'] {x : B} {c : C} {r : A} {r' : B}
    (ε₀ : g.obj r ⊗ n ⟶ c) (ε₁ : p.obj r' ⊗ q.obj n ⟶ p.obj x ⊗ q.obj c)
    (h₀ : ∀ V, Function.Bijective fun z : V ⟶ r => g.map z ▷ n ≫ ε₀)
    (h₁ : ∀ V, Function.Bijective fun z : V ⟶ r' => p.map z ▷ q.obj n ≫ ε₁)
    (d : x ⊗ f.obj r ⟶ r')
    (hd : p.map d ▷ q.obj n ≫ ε₁ = δ p x (f.obj r) ▷ q.obj n ≫ (α_ _ _ _).hom ≫
      p.obj x ◁ (e.app r ▷ q.obj n ≫ μ q (g.obj r) n ≫ q.map ε₀))
    [IsIso (exchangeMap adjg adjp e (c ⊗ n'))]
    [IsIso (adjp.projectionMap x (q.obj (c ⊗ n')))] : IsIso d := by
  let := Functor.Monoidal.mapExactPairing q n n'
  let k : (p.obj x ⊗ q.obj c) ⊗ q.obj n' ≅ p.obj x ⊗ q.obj (c ⊗ n') :=
    α_ _ _ _ ≪≫ whiskerLeftIso (p.obj x) (Functor.Monoidal.μIso q c n')
  let E := tensorRightHomEquiv (p.obj r') (q.obj n) (q.obj n') (p.obj x ⊗ q.obj c)
  refine isIso_of_universal_counit_baseChange adjg adjp e (tensorRightHomEquiv (g.obj r) n n' c ε₀)
    (E ε₁ ≫ k.hom) (fun V => ?_) (fun V => ?_) d ?_
  · refine (congrArg Function.Bijective (funext fun z => ?_)).mp
      ((tensorRightHomEquiv (g.obj V) n n' c).bijective.comp (h₀ V))
    apply (tensorRightHomEquiv (g.obj V) n n' c).symm.injective
    rw [Function.comp_apply, Equiv.symm_apply_apply, tensorRightHomEquiv_symm_naturality,
      Equiv.symm_apply_apply]
  · refine (congrArg Function.Bijective (funext fun z => ?_)).mp
      (k.homToEquiv.bijective.comp ((tensorRightHomEquiv (p.obj V) (q.obj n) (q.obj n')
        (p.obj x ⊗ q.obj c)).bijective.comp (h₁ V)))
    rw [Function.comp_apply, Function.comp_apply, Iso.homToEquiv_apply, ← Category.assoc]
    congr 1
    apply (tensorRightHomEquiv (p.obj V) (q.obj n) (q.obj n') (p.obj x ⊗ q.obj c)).symm.injective
    rw [Equiv.symm_apply_apply, tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]
  · rw [← Category.assoc, ← Iso.eq_comp_inv]
    apply (tensorRightHomEquiv (p.obj (x ⊗ f.obj r)) (q.obj n) (q.obj n')
      (p.obj x ⊗ q.obj c)).symm.injective
    rw [tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply, hd, Category.assoc,
      tensorRightHomEquiv_symm_naturality]
    have hq := tensorRightHomEquiv_map (U := q) (g.obj r) n n' c ε₀
    have hk : p.obj x ◁ (e.app r ≫ q.map (tensorRightHomEquiv (g.obj r) n n' c ε₀)) ≫ k.inv =
        (𝟙 (p.obj x) ⊗ₘ tensorRightHomEquiv (p.obj (f.obj r)) (q.obj n) (q.obj n') (q.obj c)
          (e.app r ▷ q.obj n ≫ μ q (g.obj r) n ≫ q.map ε₀)) ≫ (α_ _ _ _).inv := by
      simp only [k, Iso.trans_inv, whiskerLeftIso_inv, Functor.Monoidal.μIso_inv, id_tensorHom,
        ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc]
      congr 2
      rw [← hq]
      apply (tensorRightHomEquiv (p.obj (f.obj r)) (q.obj n) (q.obj n')
        (q.obj c)).symm.injective
      rw [Equiv.symm_apply_apply, tensorRightHomEquiv_symm_naturality]
      exact congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ _)
    rw [hk, tensorRightHomEquiv_tensor, Equiv.symm_apply_apply, id_tensorHom]

/-- **Base change and the projection formula against a dualisable object, on the left.**  If `r`
and `r'` represent maps out of `n ⊗ g -` into `c` and out of `q n ⊗ p -` into `q c ⊗ p x`, the
comparison `f r ⊗ x ⟶ r'` is invertible when the exchange map at `n' ⊗ c` and the projection map
are. -/
theorem isIso_of_universal_pairing_baseChange_right [ExactPairing n' n] {x : B} {c : C} {r : A}
    {r' : B} (ε₀ : n ⊗ g.obj r ⟶ c) (ε₁ : q.obj n ⊗ p.obj r' ⟶ q.obj c ⊗ p.obj x)
    (h₀ : ∀ V, Function.Bijective fun z : V ⟶ r => n ◁ g.map z ≫ ε₀)
    (h₁ : ∀ V, Function.Bijective fun z : V ⟶ r' => q.obj n ◁ p.map z ≫ ε₁)
    (d : f.obj r ⊗ x ⟶ r')
    (hd : q.obj n ◁ p.map d ≫ ε₁ = q.obj n ◁ δ p (f.obj r) x ≫ (α_ _ _ _).inv ≫
      (q.obj n ◁ e.app r ≫ μ q n (g.obj r) ≫ q.map ε₀) ▷ p.obj x)
    [IsIso (exchangeMap adjg adjp e (n' ⊗ c))]
    [IsIso (adjp.projectionMapRight (q.obj (n' ⊗ c)) x)] : IsIso d := by
  let := Functor.Monoidal.mapExactPairing q n' n
  let k : q.obj n' ⊗ q.obj c ⊗ p.obj x ≅ q.obj (n' ⊗ c) ⊗ p.obj x :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (Functor.Monoidal.μIso q n' c) (p.obj x)
  let E := tensorLeftHomEquiv (p.obj r') (q.obj n') (q.obj n) (q.obj c ⊗ p.obj x)
  refine isIso_of_universal_counit_baseChange_right adjg adjp e
    (tensorLeftHomEquiv (g.obj r) n' n c ε₀) (E ε₁ ≫ k.hom) (fun V => ?_) (fun V => ?_) d ?_
  · refine (congrArg Function.Bijective (funext fun z => ?_)).mp
      ((tensorLeftHomEquiv (g.obj V) n' n c).bijective.comp (h₀ V))
    apply (tensorLeftHomEquiv (g.obj V) n' n c).symm.injective
    rw [Function.comp_apply, Equiv.symm_apply_apply, tensorLeftHomEquiv_symm_naturality,
      Equiv.symm_apply_apply]
  · refine (congrArg Function.Bijective (funext fun z => ?_)).mp
      (k.homToEquiv.bijective.comp ((tensorLeftHomEquiv (p.obj V) (q.obj n') (q.obj n)
        (q.obj c ⊗ p.obj x)).bijective.comp (h₁ V)))
    rw [Function.comp_apply, Function.comp_apply, Iso.homToEquiv_apply, ← Category.assoc]
    congr 1
    apply (tensorLeftHomEquiv (p.obj V) (q.obj n') (q.obj n) (q.obj c ⊗ p.obj x)).symm.injective
    rw [Equiv.symm_apply_apply, tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply]
  · rw [← Category.assoc, ← Iso.eq_comp_inv]
    apply (tensorLeftHomEquiv (p.obj (f.obj r ⊗ x)) (q.obj n') (q.obj n)
      (q.obj c ⊗ p.obj x)).symm.injective
    rw [tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply, hd, Category.assoc,
      tensorLeftHomEquiv_symm_naturality]
    have hq := tensorLeftHomEquiv_map (U := q) (g.obj r) n n' c ε₀
    have hk : (e.app r ≫ q.map (tensorLeftHomEquiv (g.obj r) n' n c ε₀)) ▷ p.obj x ≫ k.inv =
        (tensorLeftHomEquiv (p.obj (f.obj r)) (q.obj n') (q.obj n) (q.obj c)
          (q.obj n ◁ e.app r ≫ μ q n (g.obj r) ≫ q.map ε₀) ⊗ₘ 𝟙 (p.obj x)) ≫
            (α_ _ _ _).hom := by
      simp only [k, Iso.trans_inv, whiskerRightIso_inv, Functor.Monoidal.μIso_inv, tensorHom_id,
        Iso.symm_inv, ← MonoidalCategory.comp_whiskerRight_assoc, Category.assoc]
      congr 2
      rw [← hq]
      apply (tensorLeftHomEquiv (p.obj (f.obj r)) (q.obj n') (q.obj n)
        (q.obj c)).symm.injective
      rw [Equiv.symm_apply_apply, tensorLeftHomEquiv_symm_naturality]
      exact congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ _)
    rw [hk, tensorLeftHomEquiv_tensor, Equiv.symm_apply_apply, tensorHom_id]

omit [MonoidalCategory B] in
/-- Moving a dual from a right factor to a left factor does not change a composite. -/
private theorem whiskerLeft_tensorLeftHomEquiv_comp {N N' X Y Z W : T} [ExactPairing N N']
    (h : Z ⊗ N ⟶ W) (ζ : N' ⊗ X ⟶ Y) :
    Z ◁ tensorLeftHomEquiv X N N' Y ζ ≫ (α_ _ _ _).inv ≫ h ▷ Y =
      tensorRightHomEquiv Z N N' W h ▷ X ≫ (α_ _ _ _).hom ≫ W ◁ ζ := by
  calc
    _ = 𝟙 _ ⊗≫ Z ◁ ((λ_ X).inv ≫ η_ N N' ▷ X) ⊗≫ ((Z ⊗ N) ◁ ζ ≫ h ▷ Y) := by
      simp [tensorLeftHomEquiv]; monoidal
    _ = _ := by
      rw [whisker_exchange]; simp [tensorRightHomEquiv]; monoidal

/-- **Base change and the projection formula against a dualisable object, through a unit.**  If
`r` represents maps out of `g - ⊗ n` into `b`, `η` is universal among the maps from `p c` to
`q n ⊗ -` and `r'` represents maps out of `p` into `q b ⊗ x`, the comparison `f r ⊗ c ⟶ r'` is
invertible when the exchange map at `b ⊗ n'` and the projection map are. -/
theorem isIso_of_universal_unit_baseChange [ExactPairing n n'] {b : C} {c : B} {r : A} {r' : B}
    {x : T} (ε₀ : g.obj r ⊗ n ⟶ b)
    (h₀ : ∀ V, Function.Bijective fun z : V ⟶ r => g.map z ▷ n ≫ ε₀)
    (η : p.obj c ⟶ q.obj n ⊗ x)
    (hη : ∀ y, Function.Bijective fun z : x ⟶ y => η ≫ q.obj n ◁ z)
    (κ : p.obj r' ⟶ q.obj b ⊗ x) (hκ : ∀ V, Function.Bijective fun z : V ⟶ r' => p.map z ≫ κ)
    (d : f.obj r ⊗ c ⟶ r')
    (hd : p.map d ≫ κ = δ p (f.obj r) c ≫ (e.app r ⊗ₘ η) ≫ (α_ _ _ _).inv ≫
      (μ q (g.obj r) n ≫ q.map ε₀) ▷ x)
    [IsIso (exchangeMap adjg adjp e (b ⊗ n'))]
    [IsIso (adjp.projectionMapRight (q.obj (b ⊗ n')) c)] : IsIso d := by
  let := Functor.Monoidal.mapExactPairing q n n'
  let L := fun y : T => tensorLeftHomEquiv (p.obj c) (q.obj n) (q.obj n') y
  let ζ : q.obj n' ⊗ p.obj c ⟶ x := (L x).symm η
  have hζ : L x ζ = η := (L x).apply_symm_apply η
  have : IsIso ζ := isIso_of_coyoneda_map_bijective ζ fun y => by
    refine (congrArg Function.Bijective (funext fun z => ?_)).mp
      ((L y).symm.bijective.comp (hη y))
    apply (L y).injective
    rw [Function.comp_apply, Equiv.apply_symm_apply, ← hζ]
    exact (tensorLeftHomEquiv_naturality ζ z).symm
  let θ : q.obj b ⊗ x ≅ q.obj (b ⊗ n') ⊗ p.obj c :=
    whiskerLeftIso (q.obj b) (asIso ζ).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (Functor.Monoidal.μIso q b n') (p.obj c)
  refine isIso_of_universal_counit_baseChange_right adjg adjp e
    (tensorRightHomEquiv (g.obj r) n n' b ε₀) (κ ≫ θ.hom) (fun V => ?_) (fun V => ?_) d ?_
  · refine (congrArg Function.Bijective (funext fun z => ?_)).mp
      ((tensorRightHomEquiv (g.obj V) n n' b).bijective.comp (h₀ V))
    apply (tensorRightHomEquiv (g.obj V) n n' b).symm.injective
    rw [Function.comp_apply, Equiv.symm_apply_apply, tensorRightHomEquiv_symm_naturality,
      Equiv.symm_apply_apply]
  · refine (congrArg Function.Bijective (funext fun z => ?_)).mp
      (θ.homToEquiv.bijective.comp (hκ V))
    exact Category.assoc _ _ _
  · rw [← Category.assoc, ← Iso.eq_comp_inv, hd, tensorHom_def_assoc, ← hζ,
      whiskerLeft_tensorLeftHomEquiv_comp]
    have hq := tensorRightHomEquiv_map (U := q) (g.obj r) n n' b ε₀
    dsimp only [Functor.comp_obj] at hq ⊢
    rw [hq]
    simp only [θ, Iso.trans_inv, whiskerRightIso_inv, Functor.Monoidal.μIso_inv, Iso.symm_inv,
      whiskerLeftIso_inv, asIso_hom, comp_whiskerRight, Category.assoc]

end CategoryTheory.Adjunction
