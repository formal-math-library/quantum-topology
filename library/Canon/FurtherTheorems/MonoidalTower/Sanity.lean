import Canon.CobordismProgram.NaturalWeakEquivalence.Sanity
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.HigherCat.GammaComplete.Sanity
import Canon.HigherCat.InftyCategory.Sanity
import Canon.HigherCat.KMonoidal.Sanity
import Canon.HigherCat.UnderlyingSegal
import Canon.HigherCat.ZeroTruncated.Sanity
import Canon.Lemmas.HigherCat.DiscreteTwoDelooping
import Canon.Lemmas.HigherCat.InftyNCat
import Canon.Lemmas.FurtherTheorems.MonoidalTower.StrictTower
import Canon.Lemmas.StatementNotions.Trifunctor.BarConstruction
import Canon.FurtherTheorems.MonoidalTower

/-!
# Tests for towers of monoidal Segal spaces

The term `X k` of a symmetric monoidal tower is k-monoidal, and a sequence of k-monoidal complete
n-fold Segal spaces, each the looping of the next, is a tower.  Towers are found on commutative
monoids and on vector spaces with their tensor product.  The delooping of a monoid is the second
term of a tower exactly when the monoid is commutative, so the composition of permutations belongs
to no tower.  A complete n-fold Segal space with a tower has an object, the unit.
-/

namespace FurtherTheorems.MonoidalTower

universe u

open CategoryTheory Simplicial Opposite HigherCat CartesianMonoidalCategory MonoidalCategory

variable {n : ℕ}

/-! ### The terms of a tower -/

/-- Weakly equivalent diagrams have the same homotopy invariant properties at every object. -/
theorem obj_iff_of_areWeaklyEquivalent {P : SSet.{u} → Prop}
    (hP : ∀ {K L : SSet.{u}} (f : K ⟶ L), IsWeakEquivalence f → (P K ↔ P L))
    {D : Type*} [Category* D] {F G : D ⥤ SSet.{u}}
    (h : CobordismProgram.AreWeaklyEquivalent F G) (x : D) : P (F.obj x) ↔ P (G.obj x) := by
  induction h with
  | rel F G h =>
    obtain ⟨τ, hτ⟩ := h
    exact hP _ (hτ x)
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A space is weakly contractible if and only if a weakly equivalent one is. -/
theorem isWeakEquivalence_toUnit_iff {K L : SSet.{u}} (f : K ⟶ L) (hf : IsWeakEquivalence f) :
    IsWeakEquivalence (toUnit K) ↔ IsWeakEquivalence (toUnit L) := by
  have e : f ≫ toUnit L = toUnit K := toUnit_unique _ _
  exact ⟨fun h => hf.of_comp_left (e.symm ▸ h), fun h => e ▸ hf.comp h⟩

/-- The term `X i` of a tower is weakly equivalent to the arrows of `X (i + 1)` in its first
direction. -/
theorem IsSymmetricMonoidalTower.areWeaklyEquivalent_arrows
    {X : ∀ i : ℕ, NUpleSimplicialSpace.{u} (n + i)} (h : IsSymmetricMonoidalTower X) (i : ℕ) :
    CobordismProgram.AreWeaklyEquivalent (X i)
      ((X (i + 1)).curry.obj (op ⦋1⦌) : NUpleSimplicialSpace.{u} (n + i)) := by
  obtain ⟨hk, hx⟩ := h.2 i
  have hc : IsJConnected 0 (X (i + 1)) := hk.2 0 rfl
  obtain ⟨p, -⟩ := (isJConnected_zero_iff_exists_point (n := n + i) _).1 hc
  let x : (X (i + 1)).Obj := SSet.yonedaEquiv p
  exact (hx x).trans _ _ _ (.rel _ _ ⟨hoPullbackFunctor.fst _ _, fun K =>
    NUpleSimplicialSpace.isWeakEquivalence_homSpace_fst (fun M => hk.1.2.1 M.unop) x x K.unop
      ((isJConnected_iff 0 _).1 hc 0 rfl _ rfl fun a ha => absurd ha (Fin.not_lt_zero a))⟩)

/-- The term `X k` of a tower is a k-monoidal complete n-fold Segal space (Proposition 3.24 of the
source). -/
theorem IsSymmetricMonoidalTower.isKMonoidal {X : ∀ i : ℕ, NUpleSimplicialSpace.{u} (n + i)}
    (h : IsSymmetricMonoidalTower X) (k : ℕ) : IsKMonoidal k 0 (X k) := by
  induction k with
  | zero => exact (isKMonoidal_zero_iff _).2 ((isHybrid_zero_iff _).2 h.1)
  | succ k ih =>
    have hk := (h.2 k).1
    refine ⟨by rw [Nat.zero_add]; exact hk.1, fun j hj => ?_⟩
    obtain rfl : j = k := by omega
    cases j with
    | zero => exact hk.2 0 rfl
    | succ j =>
      refine (isJConnected_iff _ _).2 fun i hi m h0 h1 => ?_
      have hi0 : (0 : Fin (n + (j + 1) + 1)) < i := Fin.lt_def.2 (by rw [hi]; exact Nat.succ_pos j)
      have hm : m = (consFunctor (n + (j + 1))).obj (⦋1⦌, fun a => m a.succ) := by
        funext a
        induction a using Fin.cases with
        | zero => exact h1 0 hi0
        | succ a => rfl
      rw [hm]
      refine (obj_iff_of_areWeaklyEquivalent isWeakEquivalence_toUnit_iff
        (h.areWeaklyEquivalent_arrows (j + 1)) (op fun a => m a.succ)).1
          ((isJConnected_iff j _).1 (ih.2 j rfl) ⟨j, by omega⟩ rfl _ ?_ fun a ha => ?_)
      · rw [← h0]
        exact congrArg m (Fin.ext hi.symm)
      · refine h1 a.succ (Fin.lt_def.2 ?_)
        rw [hi]
        exact Nat.succ_lt_succ (Fin.lt_def.1 ha)

/-- A tower is the same as a sequence of k-monoidal complete n-fold Segal spaces, one for every `k`,
each of which is the looping of the next (Proposition 3.24 of the source). -/
theorem isSymmetricMonoidalTower_iff (X : ∀ i : ℕ, NUpleSimplicialSpace.{u} (n + i)) :
    IsSymmetricMonoidalTower X ↔ ∀ k : ℕ, IsKMonoidal k 0 (X k) ∧
      ∀ x : (X (k + 1)).Obj,
        CobordismProgram.AreWeaklyEquivalent (X k) ((X (k + 1)).looping x) := by
  refine ⟨fun h k => ⟨h.isKMonoidal k, (h.2 k).2⟩, fun h => ⟨(isHybrid_zero_iff _).1
    ((isKMonoidal_zero_iff _).1 (h 0).1), fun i => ⟨?_, (h i).2⟩⟩⟩
  have := (h (i + 1)).1.of_le (Nat.succ_pos i) (by omega)
  rwa [Nat.zero_add] at this

/-! ### Examples -/

/-- A symmetric monoidal complete n-fold Segal space `A` in Segal's form gives a symmetric monoidal
structure on the space `A⟨1⟩`, whose terms are weakly equivalent to the deloopings of `A` (Section
3.3 of the source). -/
theorem exists_isSymmetricMonoidalTower_of_isSymmetricMonoidalComplete
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hA : IsSymmetricMonoidalComplete A) :
    ∃ X : ∀ k : ℕ, NUpleSimplicialSpace.{u} (n + k), X 0 = A.obj (1 : ℕ) ∧
      IsSymmetricMonoidalTower X ∧ ∀ k, ∃ φ : (iteratedDelooping k A).obj (1 : ℕ) ⟶ X k,
        ∀ K, IsWeakEquivalence (φ.app K) :=
  let ⟨X, h, hX, _, hφ⟩ := exists_isSymmetricMonoidalTower hA
  ⟨X, h, hX, hφ⟩

/-- The deloopings of a commutative monoid, as an n-category with identities only, are a symmetric
monoidal structure on it. -/
theorem isSymmetricMonoidalTower_monoidGamma (n : ℕ) (M : Type u) [AddCommMonoid M] :
    IsSymmetricMonoidalTower fun k => (iteratedDelooping k (monoidGamma n M)).obj (1 : ℕ) :=
  isSymmetricMonoidalTower_iteratedDelooping
    (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma n M)

/-- Every commutative monoid, as an n-category with identities only, has a symmetric monoidal
structure. -/
theorem exists_isSymmetricMonoidalTower_iso (n : ℕ) (M : Type u) [AddCommMonoid M] :
    ∃ X : ∀ i : ℕ, NUpleSimplicialSpace.{u} (n + i), IsSymmetricMonoidalTower X ∧
      Nonempty (X 0 ≅ NUpleSimplicialSpace.const n (discrete.obj M)) :=
  ⟨_, isSymmetricMonoidalTower_monoidGamma n M,
    ⟨(Functor.const _).mapIso (discrete.mapIso (Equiv.funUnique (Fin 1) M).toIso)⟩⟩

/-- The tensor product of vector spaces gives a symmetric monoidal structure on the complete Segal
space of vector spaces. -/
theorem exists_isSymmetricMonoidalTower_vectGamma (K : Type u) [Field K] :
    ∃ X : ∀ k : ℕ, NUpleSimplicialSpace (1 + k), X 0 = (vectGamma K).obj (1 : ℕ) ∧
      IsSymmetricMonoidalTower X ∧ ∀ k, ∃ φ : (iteratedDelooping k (vectGamma K)).obj (1 : ℕ) ⟶ X k,
        ∀ K, IsWeakEquivalence (φ.app K) :=
  exists_isSymmetricMonoidalTower_of_isSymmetricMonoidalComplete
    (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K)

/-! ### The unit -/

/-- A complete n-fold Segal space with a symmetric monoidal structure has an object, the unit. -/
theorem IsSymmetricMonoidalTower.nonempty_obj {X : ∀ i : ℕ, NUpleSimplicialSpace.{u} (n + i)}
    (h : IsSymmetricMonoidalTower X) : Nonempty (X 0).Obj := by
  obtain ⟨p, -⟩ := (isJConnected_zero_iff_exists_point (n := n) _).1 ((h.2 0).1.2 0 rfl)
  let x : (X 1).Obj := SSet.yonedaEquiv p
  refine (obj_iff_of_areWeaklyEquivalent (P := fun K => Nonempty (K _⦋0⦌)) (fun f hf => ?_)
    (h.areWeaklyEquivalent_arrows 0) _).2 ⟨((X 1).map (toZero _).op).app _ x⟩
  refine ⟨fun ⟨a⟩ => ⟨f.app _ a⟩, fun ⟨b⟩ => ?_⟩
  obtain ⟨c, -⟩ := hf.bijective_mapπ₀.2 (SSet.π₀.mk b)
  exact ⟨(SSet.π₀.mk_surjective c).choose⟩

/-! ### The product is commutative -/

/-- A homotopy invariant property of spaces that holds for the contractible ones and passes to
products holds for a level of the term `X (i + 1)` of a tower if it holds for the level of `X i`
over the other indices. -/
theorem IsSymmetricMonoidalTower.obj_succ {P : SSet.{u} → Prop}
    (hP : ∀ {K L : SSet.{u}} (f : K ⟶ L), IsWeakEquivalence f → (P K ↔ P L))
    (h0 : ∀ {K : SSet.{u}}, IsWeakEquivalence (toUnit K) → P K)
    (hprod : ∀ {K L : SSet.{u}} [SSet.KanComplex K] [SSet.KanComplex L], P K → P L → P (K ⊗ L))
    {X : ∀ i : ℕ, NUpleSimplicialSpace.{u} (n + i)} (h : IsSymmetricMonoidalTower X) {i : ℕ}
    (K : Fin (n + i + 1) → SimplexCategory) (hi : P ((X i).obj (op fun a => K a.succ))) :
    P ((X (i + 1)).obj (op K)) := by
  have hY : IsKMonoidal 1 i (X (i + 1)) := (h.2 i).1
  let L := (consFunctor (n + i)).obj (⦋0⦌, fun a => K a.succ)
  have e : ∀ b : ℕ, (sliceFunctor (0 : Fin (n + i + 1)) L).obj ⦋b⦌ =
      (consFunctor (n + i)).obj (⦋b⦌, fun a => K a.succ) :=
    fun b => funext (Fin.cases rfl fun _ => rfl)
  have key : ∀ b : ℕ, P ((X (i + 1)).slice 0 L _⦋b⦌) := fun b => by
    induction b with
    | zero =>
      exact h0 ((isJConnected_iff 0 _).1 (hY.2 0 rfl) 0 rfl _ rfl fun a ha =>
        absurd ha (Fin.not_lt_zero a))
    | succ b ih =>
      have : SSet.KanComplex ((X (i + 1)).slice 0 L _⦋b⦌) := hY.1.2.1 _
      have : SSet.KanComplex ((X (i + 1)).slice 0 L _⦋1⦌) := hY.1.2.1 _
      refine (hP _ (hY.isWeakEquivalence_lift_subinterval L b 1)).2 (hprod ih ?_)
      refine (congrArg (fun M => P ((X (i + 1)).obj (op M))) (e 1)).mpr ?_
      exact (obj_iff_of_areWeaklyEquivalent hP (h.areWeaklyEquivalent_arrows i) _).1 hi
  have hK : K = (sliceFunctor (0 : Fin (n + i + 1)) L).obj ⦋(K 0).len⦌ :=
    funext (Fin.cases rfl fun _ => rfl)
  exact (congrArg (fun M => P ((X (i + 1)).obj (op M))) hK).mpr (key _)

/-- A product of two homotopically discrete Kan complexes is homotopically discrete. -/
theorem isHomotopicallyDiscrete_tensor {K L : SSet.{u}} [SSet.KanComplex K] [SSet.KanComplex L]
    (hK : IsHomotopicallyDiscrete K) (hL : IsHomotopicallyDiscrete L) :
    IsHomotopicallyDiscrete (K ⊗ L) := by
  let e : discrete.obj (SSet.π₀ K) ⊗ discrete.obj (SSet.π₀ L) ⟶
      discrete.obj (SSet.π₀ K × SSet.π₀ L) :=
    { app := fun _ => ↾fun p => p
      naturality := fun _ _ _ => rfl }
  have : IsIso e := by
    have : ∀ n, IsIso (e.app n) := fun n => (isIso_iff_bijective _).2 Function.bijective_id
    exact NatIso.isIso_of_isIso_app _
  have := discrete_kanComplex (SSet.π₀ K)
  have := discrete_kanComplex (SSet.π₀ L)
  exact (isWeakEquivalence_toComponents_iff_exists _).2
    ⟨_, _, (isWeakEquivalence_tensorHom_of_kanComplex hK hL).comp (isWeakEquivalence_of_isIso e)⟩

/-- A product of two weakly contractible Kan complexes is weakly contractible. -/
theorem isWeakEquivalence_toUnit_tensor {K L : SSet.{u}} [SSet.KanComplex K] [SSet.KanComplex L]
    (hK : IsWeakEquivalence (toUnit K)) (hL : IsWeakEquivalence (toUnit L)) :
    IsWeakEquivalence (toUnit (K ⊗ L)) := by
  have e : (toUnit K ⊗ₘ toUnit L) ≫ (λ_ (𝟙_ SSet.{u})).hom = toUnit (K ⊗ L) := toUnit_unique _ _
  rw [← e]
  exact (isWeakEquivalence_tensorHom_of_kanComplex hK hL).comp (isWeakEquivalence_of_isIso _)

/-- Exchanging the two indices turns a slice in one direction into one in the other. -/
theorem sliceFunctor_comp_swap (i : Fin 2) (k : Fin 2 → SimplexCategory) :
    sliceFunctor i k ⋙ (Functor.pi' fun j : Fin 2 => Pi.eval (fun _ => SimplexCategory) j.rev) =
      sliceFunctor i.rev fun j => k j.rev := by
  refine Functor.pi_ext _ _ fun j => ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- **Eckmann–Hilton**: if the second term of a tower on a 0-category is the delooping of a monoid,
then the monoid is commutative. -/
theorem IsSymmetricMonoidalTower.mul_comm {M : Type u} [Monoid M]
    {X : ∀ i : ℕ, NUpleSimplicialSpace.{u} (0 + i)} (h : IsSymmetricMonoidalTower X)
    (e : CobordismProgram.AreWeaklyEquivalent (X 1)
      (NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete))) (g g' : M) :
    g * g' = g' * g := by
  let Y : NUpleSimplicialSpace.{u} 2 := X 2
  have hY : IsKMonoidal 2 0 Y := h.isKMonoidal 2
  have hd : ∀ K, IsHomotopicallyDiscrete (Y.obj K) := fun K =>
    h.obj_succ (i := 1)
      (fun _ => ZeroTruncatedSanity.isHomotopicallyDiscrete_iff_of_isWeakEquivalence)
      ZeroTruncatedSanity.isHomotopicallyDiscrete_of_isWeakEquivalence_toUnit
      isHomotopicallyDiscrete_tensor K.unop ((obj_iff_of_areWeaklyEquivalent
      (fun _ => ZeroTruncatedSanity.isHomotopicallyDiscrete_iff_of_isWeakEquivalence) e _).2
        (ZeroTruncatedSanity.isHomotopicallyDiscrete_discrete _))
  let s : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory) :=
    Functor.pi' fun j : Fin 2 => Pi.eval (fun _ => SimplexCategory) j.rev
  have hc : IsNUpleSegal ((NUpleSimplicialSpace.components 2).obj Y) :=
    (isNUpleSegal_iff_of_levelwise ((NUpleSimplicialSpace.toComponents 2).app Y)
      (fun K => hY.1.2.1 K.unop) (fun _ => discrete_kanComplex _) hd).1 hY.1.1.1
  have hseg : IsNUpleSegal ((s.op ⋙ Y ⋙ SSet.π₀Functor) ⋙ discrete : NUpleSimplicialSpace.{u} 2) :=
    fun i k => (congrArg (fun F : SimplexCategory ⥤ (Fin 2 → SimplexCategory) =>
      IsSegalSpace (F.op ⋙ (NUpleSimplicialSpace.components 2).obj Y))
        (sliceFunctor_comp_swap i k)).mpr (hc _ _)
  refine mul_comm_of_isNUpleSegal_discrete hseg (fun i x _ hi => ?_) ?_ g g'
  · refine (isWeakEquivalence_toUnit_iff _ (hd (op (s.obj x)))).1 ?_
    fin_cases i
    · exact h.obj_succ (i := 1) isWeakEquivalence_toUnit_iff id isWeakEquivalence_toUnit_tensor _
        ((isJConnected_iff 0 _).1 ((h.2 0).1.2 0 rfl) 0 rfl _ hi fun a ha =>
          absurd ha (Fin.not_lt_zero a))
    · exact (isJConnected_iff 0 Y).1 ((h.2 1).1.2 0 rfl) 0 rfl _ hi fun a ha =>
        absurd ha (Fin.not_lt_zero a)
  · let ι : SimplexCategory ⥤ (Fin 1 → SimplexCategory) := Functor.pi' fun _ => 𝟭 _
    have e' : CobordismProgram.AreWeaklyEquivalent
        (Y.curry.obj (op ⦋1⦌) : NUpleSimplicialSpace.{u} 1)
        (NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete)) :=
      ((h.areWeaklyEquivalent_arrows 1).symm _ _).trans _ _ _ e
    let φ := (CobordismProgram.NaturalWeakEquivalenceSanity.nonempty_π₀_iso e').some
    have es : sliceFunctor (0 : Fin 2) (fun _ => ⦋1⦌) ⋙ s =
        ι ⋙ (Functor.curry.obj (consFunctor 1)).obj ⦋1⦌ :=
      Functor.pi_ext _ _ fun j => by fin_cases j <;> rfl
    exact eqToIso (congrArg (fun F : SimplexCategory ⥤ (Fin 2 → SimplexCategory) =>
      F.op ⋙ Y ⋙ SSet.π₀Functor) es) ≪≫ Functor.isoWhiskerLeft ι.op φ ≪≫
        NatIso.ofComponents (fun a => (π₀DiscreteEquiv ((nerve (SingleObj M)).obj a)).toIso)
          fun f => by
            ext c
            exact π₀DiscreteEquiv_mapπ₀ ((nerve (SingleObj M)).map f).hom c

/-- The first delooping of a commutative monoid, as a category with identities only, is its bar
construction. -/
def deloopingMonoidGammaIso (A : Type u) [AddCommMonoid A] :
    (iteratedDelooping 1 (monoidGamma 0 A)).obj (1 : ℕ) ≅
      NUpleSimplicialSpace.ofSimplicial.obj (StatementNotions.OneLabel.bar A ⋙ discrete) :=
  (deloopingSpaceFunctor 0).mapIso
    (Functor.isoWhiskerRight SegalGamma.smashRightOneIso (monoidGamma 0 A) ≪≫
      (monoidGamma 0 A).leftUnitor) ≪≫ NatIso.ofComponents fun _ => Iso.refl _

open StatementNotions.OneLabel in
/-- The bar construction of a commutative monoid is its nerve. -/
def barNerveIso (M : Type u) [CommMonoid M] : bar (Additive M) ≅ nerve (SingleObj M) where
  hom := toNerve ≫ nerveMap
    (SingleObj.mapHom Mᵐᵒᵖ M (MulOpposite.opMulEquiv (M := M)).symm.toMonoidHom)
  inv := nerveMap (SingleObj.mapHom M Mᵐᵒᵖ (MulOpposite.opMulEquiv (M := M)).toMonoidHom) ≫ ofNerve
  hom_inv_id := by
    ext n a
    exact funext fun t => sumOn_succ (A := Additive M) a t
  inv_hom_id := by
    ext n x
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact congrArg Additive.toMul (sumOn_arrowsOf (S := M) ((nerveMap (SingleObj.mapHom M Mᵐᵒᵖ
      (MulOpposite.opMulEquiv (M := M)).toMonoidHom)).app n x) (leOfHom f))

/-- A monoid is commutative if and only if its delooping is the second term of a tower. -/
theorem exists_isSymmetricMonoidalTower_iff (M : Type u) [Monoid M] :
    (∃ X : ∀ i : ℕ, NUpleSimplicialSpace.{u} (0 + i), IsSymmetricMonoidalTower X ∧
      CobordismProgram.AreWeaklyEquivalent (X 1)
        (NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete))) ↔
      ∀ g g' : M, g * g' = g' * g := by
  refine ⟨fun ⟨_, h, e⟩ => h.mul_comm e, fun h => ?_⟩
  let : CommMonoid M := { mul_comm := h }
  exact ⟨_, isSymmetricMonoidalTower_monoidGamma 0 (Additive M),
    CobordismProgram.NaturalWeakEquivalenceSanity.areWeaklyEquivalent_of_iso
      (deloopingMonoidGammaIso (Additive M) ≪≫ NUpleSimplicialSpace.ofSimplicial.mapIso
        (Functor.isoWhiskerRight (barNerveIso M) discrete))⟩

/-- The permutations of three letters form a monoidal set by their composition, and no symmetric
monoidal structure on it has this composition as its product. -/
theorem not_isSymmetricMonoidalTower_perm :
    IsKMonoidal 1 0 (NUpleSimplicialSpace.ofSimplicial.obj
        (nerve (SingleObj (Equiv.Perm (Fin 3))) ⋙ discrete)) ∧
      ∀ X : ∀ i : ℕ, NUpleSimplicialSpace.{0} (0 + i),
        CobordismProgram.AreWeaklyEquivalent (X 1) (NUpleSimplicialSpace.ofSimplicial.obj
          (nerve (SingleObj (Equiv.Perm (Fin 3))) ⋙ discrete)) → ¬ IsSymmetricMonoidalTower X :=
  ⟨isKMonoidal_nerve_singleObj _, fun _ e h => absurd (congrArg (fun σ => σ 0)
    (h.mul_comm e (Equiv.swap 0 1) (Equiv.swap 1 2))) (by decide)⟩

end FurtherTheorems.MonoidalTower
