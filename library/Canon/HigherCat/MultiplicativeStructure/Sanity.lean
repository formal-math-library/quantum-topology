import Canon.HigherCat.MultiplicativeStructure
import Canon.HigherCat.LocalSystem.Sanity
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.GammaMonoid

/-!
# Tests for multiplicative structures on local systems

* The two projections are the Segal morphisms and the product is induced by the fold map.
* Associativity on the middle and the last summand, and the unit law for the second component,
  follow from the laws.
* Constant local systems are multiplicative on every symmetric monoidal (∞,n)-category.
* On a commutative monoid `M` a family of groups `A a` is multiplicative exactly by maps
  `A a ⟶ A (a + b)` that compose as the sums do and are identities for `b = 0`: constant
  components must be identities, characters of `M` give non-constant structures, and the family
  `ℤ, 0` on `ℤ/2` has none.
-/

namespace HigherCat

namespace MultiplicativeStructureSanity

open CategoryTheory Simplicial Opposite LocalSystemSanity

universe u

variable {n : ℕ} {C : NUpleSimplicialSpace.{u} n} (S : SymmMonoidalStructure C)

/-- The two projections are the Segal morphisms and the product comes from the fold map. -/
theorem toUnderlying_eq :
    S.toUnderlying ![1, 0] =
        S.gamma.map (SegalGamma.segalMorphism 2 0) ≫ S.underlyingIso.hom ∧
      S.toUnderlying ![0, 1] =
        S.gamma.map (SegalGamma.segalMorphism 2 1) ≫ S.underlyingIso.hom ∧
      S.toUnderlying ![1, 1] = S.gamma.map SegalGamma.fold ≫ S.underlyingIso.hom := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · refine congrArg (fun f => S.gamma.map f ≫ S.underlyingIso.hom) ?_
      apply InducedCategory.hom_ext
      apply Pointed.Hom.ext
      funext j
      fin_cases j <;> rfl

theorem pullHom_eqToHom {D : Type*} [Category D] (L : Dᵒᵖ ⥤ Cat.{u, u + 1}) {U V W W' : D}
    (g : U ⟶ V) {p : V ⟶ W} {q : V ⟶ W'} {A : L.obj (op W)} {B : L.obj (op W')}
    (h : L.pullObj p A = L.pullObj q B) {A' B' : L.obj (op U)} (hA : L.pullObj (g ≫ p) A = A')
    (hB : L.pullObj (g ≫ q) B = B') :
    L.pullHom g (eqToHom h) hA hB =
      eqToHom (by rw [← hA, ← hB, L.pullObj_comp, L.pullObj_comp, h]) := by
  simp [Functor.pullHom, eqToHom_map]

/-- A constant local system, ending in any group, is multiplicative. -/
noncomputable def constMultiplicative (A : AddCommGrpCat.{u}) :
    MultiplicativeStructure S ((constFamily A n).1 C) where
  mulFirst := eqToHom (((constFamily A n).2 _).trans ((constFamily A n).2 _).symm)
  mulSecond := eqToHom (((constFamily A n).2 _).trans ((constFamily A n).2 _).symm)
  comm := pullHom_eqToHom _ _ _ _ _
  assoc_first := by
    simp only [SymmMonoidalStructure.pullAlong, pullHom_eqToHom, eqToHom_trans]
  unit := by
    simp only [SymmMonoidalStructure.pullAlong, pullHom_eqToHom, eqToHom_refl]

/-- Constant coefficients exist on every symmetric monoidal (∞,n)-category. -/
theorem nonempty_multiplicativeStructure_constFamily (A : AddCommGrpCat.{u}) :
    Nonempty (MultiplicativeStructure S ((constFamily A n).1 C)) :=
  ⟨constMultiplicative S A⟩

/-! ### The remaining laws -/

theorem pullAlong_pullAlong {A : LocalSystem C} {m k l : ℕ} (f : Fin m → Fin (k + 1))
    (g : Fin k → Fin (l + 1)) {p q : Fin l → Fin 2} {p' q' : Fin k → Fin 2}
    {p'' q'' : Fin m → Fin 2}
    (φ : (LocalSystem.pullback (S.toUnderlying p)).obj A ⟶
      (LocalSystem.pullback (S.toUnderlying q)).obj A)
    (hp : (fun β => (Fin.cons 0 p : Fin (l + 1) → Fin 2) (g β)) = p')
    (hq : (fun β => (Fin.cons 0 q : Fin (l + 1) → Fin 2) (g β)) = q')
    (hp' : (fun β => (Fin.cons 0 p' : Fin (k + 1) → Fin 2) (f β)) = p'')
    (hq' : (fun β => (Fin.cons 0 q' : Fin (k + 1) → Fin 2) (f β)) = q'')
    {h : Fin m → Fin (l + 1)} (e : (fun β => (Fin.cons 0 g : Fin (k + 1) → Fin (l + 1)) (f β)) = h)
    (hp'' : (fun β => (Fin.cons 0 p : Fin (l + 1) → Fin 2) (h β)) = p'')
    (hq'' : (fun β => (Fin.cons 0 q : Fin (l + 1) → Fin 2) (h β)) = q'') :
    S.pullAlong f (S.pullAlong g φ hp hq) hp' hq' = S.pullAlong h φ hp'' hq'' := by
  unfold SymmMonoidalStructure.pullAlong
  rw [(localSystemFunctor n).pullHom_pullHom]
  exact (localSystemFunctor n).pullHom_congr
    (by rw [← S.gamma.map_comp, SegalGamma.ofFun_comp, e]) _ _ _

/-- Pulling back respects composition. -/
theorem pullAlong_comp {A : LocalSystem C} {m k : ℕ} (f : Fin m → Fin (k + 1))
    {p q r : Fin k → Fin 2} {p' q' r' : Fin m → Fin 2}
    (φ : (LocalSystem.pullback (S.toUnderlying p)).obj A ⟶
      (LocalSystem.pullback (S.toUnderlying q)).obj A)
    (ψ : (LocalSystem.pullback (S.toUnderlying q)).obj A ⟶
      (LocalSystem.pullback (S.toUnderlying r)).obj A)
    (hp : (fun β => (Fin.cons 0 p : Fin (k + 1) → Fin 2) (f β)) = p')
    (hq : (fun β => (Fin.cons 0 q : Fin (k + 1) → Fin 2) (f β)) = q')
    (hr : (fun β => (Fin.cons 0 r : Fin (k + 1) → Fin 2) (f β)) = r') :
    S.pullAlong f (φ ≫ ψ) hp hr = S.pullAlong f φ hp hq ≫ S.pullAlong f ψ hq hr := by
  unfold SymmMonoidalStructure.pullAlong
  rw [(localSystemFunctor n).pullHom_comp]
  simp [Functor.pullHom]

variable {S} {A : LocalSystem C} (σ : MultiplicativeStructure S A)

/-- The first component is the exchange of the second. -/
theorem comm_symm : S.pullAlong ![2, 1] σ.mulSecond = σ.mulFirst := by
  rw [← σ.comm, pullAlong_pullAlong S ![2, 1] ![2, 1] σ.mulFirst _ _ _ _ (h := Fin.succ)
    (by decide) (by decide) (by decide)]
  unfold SymmMonoidalStructure.pullAlong
  exact ((localSystemFunctor n).pullHom_of_eq_id
    (by rw [SegalGamma.ofFun_id]; exact S.gamma.map_id _) _ _ _).trans (by simp)

/-- The associativity law read after a rearrangement `f` of three factors. -/
theorem assoc_first_perm (f : Fin 3 → Fin 4) {g₁ g₂ g₃ : Fin 3 → Fin 3} {p q r : Fin 3 → Fin 2}
    (h₁ : (fun β => (Fin.cons 0 ![1, 2, 0] : Fin 4 → Fin 3) (f β)) = g₁)
    (h₂ : (fun β => (Fin.cons 0 ![1, 1, 2] : Fin 4 → Fin 3) (f β)) = g₂)
    (h₃ : (fun β => (Fin.cons 0 ![1, 2, 2] : Fin 4 → Fin 3) (f β)) = g₃)
    (hp : (fun β => (Fin.cons 0 ![1, 0, 0] : Fin 4 → Fin 2) (f β)) = p)
    (hq : (fun β => (Fin.cons 0 ![1, 1, 0] : Fin 4 → Fin 2) (f β)) = q)
    (hr : (fun β => (Fin.cons 0 ![1, 1, 1] : Fin 4 → Fin 2) (f β)) = r)
    (a₁ : (fun β => (Fin.cons 0 ![1, 0] : Fin 3 → Fin 2) (g₁ β)) = p)
    (b₁ : (fun β => (Fin.cons 0 ![1, 1] : Fin 3 → Fin 2) (g₁ β)) = q)
    (a₂ : (fun β => (Fin.cons 0 ![1, 0] : Fin 3 → Fin 2) (g₂ β)) = q)
    (b₂ : (fun β => (Fin.cons 0 ![1, 1] : Fin 3 → Fin 2) (g₂ β)) = r)
    (a₃ : (fun β => (Fin.cons 0 ![1, 0] : Fin 3 → Fin 2) (g₃ β)) = p)
    (b₃ : (fun β => (Fin.cons 0 ![1, 1] : Fin 3 → Fin 2) (g₃ β)) = r) :
    S.pullAlong g₁ σ.mulFirst a₁ b₁ ≫ S.pullAlong g₂ σ.mulFirst a₂ b₂ =
      S.pullAlong g₃ σ.mulFirst a₃ b₃ := by
  have h : S.pullAlong f _ hp hr = S.pullAlong f _ hp hr := congrArg (fun φ => S.pullAlong f φ hp hr) σ.assoc_first
  rw [pullAlong_comp S f _ _ hp hq hr, pullAlong_pullAlong S f _ _ _ _ hp hq h₁ a₁ b₁,
    pullAlong_pullAlong S f _ _ _ _ hq hr h₂ a₂ b₂,
    pullAlong_pullAlong S f _ _ _ _ hp hr h₃ a₃ b₃] at h
  exact h

/-- Associativity holds on the summand of the middle of three factors. -/
theorem assoc_middle :
    S.pullAlong (p' := ![0, 1, 0]) (q' := ![1, 1, 0]) ![1, 2, 0] σ.mulSecond ≫
        S.pullAlong (q' := ![1, 1, 1]) ![1, 1, 2] σ.mulFirst =
      S.pullAlong (q' := ![0, 1, 1]) ![0, 1, 2] σ.mulFirst ≫
        S.pullAlong ![1, 2, 2] σ.mulSecond := by
  rw [← σ.comm,
    pullAlong_pullAlong S ![1, 2, 0] ![2, 1] σ.mulFirst _ _ _ _ (h := ![2, 1, 0])
      (by decide) (by decide) (by decide),
    pullAlong_pullAlong S ![1, 2, 2] ![2, 1] σ.mulFirst _ _ _ _ (h := ![2, 1, 1])
      (by decide) (by decide) (by decide),
    assoc_first_perm σ ![2, 1, 3] (g₃ := ![2, 1, 2]) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ _ _ _ (by decide) (by decide),
    assoc_first_perm σ ![3, 1, 2] (g₃ := ![2, 1, 2]) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ _ _ _ (by decide) (by decide)]

/-- Associativity holds on the summand of the last of three factors. -/
theorem assoc_last :
    S.pullAlong (p' := ![0, 0, 1]) (q' := ![1, 1, 1]) ![1, 1, 2] σ.mulSecond =
      S.pullAlong (q' := ![0, 1, 1]) ![0, 1, 2] σ.mulSecond ≫
        S.pullAlong ![1, 2, 2] σ.mulSecond := by
  rw [← σ.comm,
    pullAlong_pullAlong S ![1, 1, 2] ![2, 1] σ.mulFirst _ _ _ _ (h := ![2, 2, 1])
      (by decide) (by decide) (by decide),
    pullAlong_pullAlong S ![0, 1, 2] ![2, 1] σ.mulFirst _ _ _ _ (h := ![0, 2, 1])
      (by decide) (by decide) (by decide),
    pullAlong_pullAlong S ![1, 2, 2] ![2, 1] σ.mulFirst _ _ _ _ (h := ![2, 1, 1])
      (by decide) (by decide) (by decide),
    assoc_first_perm σ ![3, 2, 1] (g₃ := ![2, 2, 1]) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ _ _ _ (by decide) (by decide)]

/-- With the unit as first factor the second component is the identity. -/
theorem unit_second : S.pullAlong (p' := ![1]) (q' := ![1]) ![2] σ.mulSecond = 𝟙 _ := by
  rw [← σ.comm, pullAlong_pullAlong S ![2] ![2, 1] σ.mulFirst _ _ _ _ (h := ![1])
    (by decide) (by decide) (by decide)]
  exact σ.unit

/-! ### Families of groups on a commutative monoid -/

section Monoid

variable (M : Type u) [AddCommMonoid M]

/-- The commutative monoid `M` as a symmetric monoidal ∞-groupoid. -/
noncomputable def monoidStructure :
    SymmMonoidalStructure (((gammaConst 0).obj (AddCommMonCat.of M)).obj (1 : ℕ)) :=
  ⟨(gammaConst 0).obj (AddCommMonCat.of M),
    ⟨⟨fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩,
        fun m l => isWeakEquivalence_pi_lift_gammaMonoid _ m l⟩,
      fun m => ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun _ => discrete_kanComplex (Fin m → M),
        fun i => i.elim0⟩⟩,
    Iso.refl _⟩

variable {M} (A : M → AddCommGrpCat.{u})

/-- An edge of a discrete space joins a vertex to itself. -/
theorem edge_eq {m : SegalGamma}
    {x y : ((SSet.truncation 2).obj
      ((((gammaConst 0).obj (AddCommMonCat.of M)).obj m).obj (op (zeroIndex 0)))).obj
        (op ⟨⦋0⦌, by decide⟩)}
    (e : SSet.Truncated.Edge x y) : x = y := by
  exact e.src_eq.symm.trans e.tgt_eq

/-- A family of groups indexed by the elements of `M`, as a local system on `M`. -/
noncomputable def familySystem :
    LocalSystem (((gammaConst 0).obj (AddCommMonCat.of M)).obj (1 : ℕ)) :=
  SSet.Truncated.HomotopyCategory.lift (fun x => A (x 0))
    (fun e => eqToHom (by rw [edge_eq e]))
    (fun _ => eqToHom_refl _ _) (fun _ => eqToHom_trans _ _)

variable {A}
  (φ : (LocalSystem.pullback ((monoidStructure M).toUnderlying ![1, 0])).obj (familySystem A) ⟶
    (LocalSystem.pullback ((monoidStructure M).toUnderlying ![1, 1])).obj (familySystem A))

theorem push_first (t : Fin 2 → M) :
    gammaPush (SegalGamma.ofFun ![(1 : Fin 2), 0]).hom.toFun t 0 = t 0 := by
  simp [gammaPush, SegalGamma.ofFun, Fin.sum_univ_two]

theorem push_sum (t : Fin 2 → M) :
    gammaPush (SegalGamma.ofFun ![(1 : Fin 2), 1]).hom.toFun t 0 = t 0 + t 1 := by
  simp [gammaPush, SegalGamma.ofFun, Fin.sum_univ_two]

theorem push_second (t : Fin 2 → M) :
    gammaPush (SegalGamma.ofFun ![(0 : Fin 2), 1]).hom.toFun t 0 = t 1 := by
  simp [gammaPush, SegalGamma.ofFun, Fin.sum_univ_two]

/-- The first component over the pair `(a, b)`. -/
noncomputable def component (a b : M) : A a ⟶ A (a + b) :=
  eqToHom (congrArg A (push_first ![a, b]).symm) ≫
    φ.app (SSet.Truncated.HomotopyCategory.mk ![a, b]) ≫
      eqToHom (congrArg A (push_sum ![a, b]))

theorem eq_conj {D : Type*} [Category D] {X Y X' Y' : D} (φ : X ⟶ Y) (h : X' = X) (k : Y = Y') :
    φ = eqToHom h.symm ≫ (eqToHom h ≫ φ ≫ eqToHom k) ≫ eqToHom k.symm := by
  subst h k; simp

theorem app_eq (t : Fin 2 → M) :
    φ.app (SSet.Truncated.HomotopyCategory.mk t) =
      eqToHom (congrArg A (push_first t)) ≫ component φ (t 0) (t 1) ≫
        eqToHom (congrArg A (push_sum t).symm) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, t = ![a, b] :=
    ⟨t 0, t 1, funext fun i => by fin_cases i <;> rfl⟩
  exact eq_conj _ _ _

theorem comp_conj {D : Type*} [Category D] {X Y Z X' Y' Z' : D} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (h : X' = X) (k : Y = Y') (h' : Y' = Y) (k' : Z = Z') :
    (eqToHom h ≫ φ ≫ eqToHom k) ≫ eqToHom h' ≫ ψ ≫ eqToHom k' =
      eqToHom h ≫ (φ ≫ ψ) ≫ eqToHom k' := by
  subst h k k'; simp

theorem eq_of_conj {D : Type*} [Category D] {X Z Z₁ X' Z' : D} {φ : X ⟶ Z} {ψ : X ⟶ Z₁}
    (h : X' = X) (k : Z = Z') (e : Z' = Z₁)
    (H : eqToHom h ≫ φ ≫ eqToHom k = eqToHom h ≫ ψ ≫ eqToHom e.symm) :
    φ = ψ ≫ eqToHom (e.symm.trans k.symm) := by
  subst h k e; simpa using H

theorem eq_eqToHom_of_conj {D : Type*} [Category D] {X Y X' : D} {φ : X ⟶ Y} (h : X' = X)
    (k : Y = X') (e : X = Y) (H : eqToHom h ≫ φ ≫ eqToHom k = 𝟙 X') : φ = eqToHom e := by
  subst h e; simpa using H

theorem conj_cancel {D : Type*} [Category D] {X Y X' Y' : D} (φ : X ⟶ Y) (h : X' = X) (k : Y = Y')
    (h' : X = X') (k' : Y' = Y) :
    eqToHom h' ≫ (eqToHom h ≫ φ ≫ eqToHom k) ≫ eqToHom k' = φ := by
  subst h k; simp

theorem conj_eq_id {D : Type*} [Category D] {X Y X' : D} {φ : X ⟶ Y} {e : X = Y}
    (H : φ = eqToHom e) (h : X' = X) (k : Y = X') : eqToHom h ≫ φ ≫ eqToHom k = 𝟙 X' := by
  subst H e h; simp

theorem conj_absorb {D : Type*} [Category D] {X Y Y₁ X' Y' : D} (φ : X ⟶ Y) (h : X' = X)
    (e : Y = Y₁) (k : Y₁ = Y') (k' : Y = Y') :
    eqToHom h ≫ (φ ≫ eqToHom e) ≫ eqToHom k = eqToHom h ≫ φ ≫ eqToHom k' := by
  subst h e k; simp

theorem conj_trans {D : Type*} [Category D] {X₀ Y₀ X Y X' Y' : D} (φ : X ⟶ Y) (h : X₀ = X)
    (k : Y = Y₀) (h' : X' = X₀) (k' : Y₀ = Y') :
    eqToHom h' ≫ (eqToHom h ≫ φ ≫ eqToHom k) ≫ eqToHom k' =
      eqToHom (h'.trans h) ≫ φ ≫ eqToHom (k.trans k') := by
  subst h k h' k'; simp

/-- The value of a pulled back component at a tuple. -/
theorem pullAlong_app {m : ℕ} (f : Fin m → Fin 3) {p' q' : Fin m → Fin 2}
    (hp : (fun β => (Fin.cons 0 ![1, 0] : Fin 3 → Fin 2) (f β)) = p')
    (hq : (fun β => (Fin.cons 0 ![1, 1] : Fin 3 → Fin 2) (f β)) = q')
    (v : Fin m → M) (w : Fin 2 → M)
    (hw : gammaPush (SegalGamma.ofFun f).hom.toFun v = w)
    (h : ((LocalSystem.pullback ((monoidStructure M).toUnderlying p')).obj (familySystem A)).obj
      (SSet.Truncated.HomotopyCategory.mk v) = A (w 0))
    (k : A (w 0 + w 1) = ((LocalSystem.pullback ((monoidStructure M).toUnderlying q')).obj
      (familySystem A)).obj (SSet.Truncated.HomotopyCategory.mk v)) :
    ((monoidStructure M).pullAlong f φ hp hq).app
        (SSet.Truncated.HomotopyCategory.mk v) =
      eqToHom h ≫ component φ (w 0) (w 1) ≫ eqToHom k := by
  subst hw
  unfold SymmMonoidalStructure.pullAlong CategoryTheory.Functor.pullHom
  refine ((NatTrans.comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (eqToHom_app _ _)
    ((NatTrans.comp_app _ _ _).trans (congrArg₂ (· ≫ ·)
      (show ((localSystemFunctor 0).pullMap ((monoidStructure M).gamma.map (SegalGamma.ofFun f))
          φ).app (SSet.Truncated.HomotopyCategory.mk v) = _ from
        app_eq φ (gammaPush (SegalGamma.ofFun f).hom.toFun v))
      (eqToHom_app _ _))))).trans ?_
  exact conj_trans _ _ _ _ _

variable (σ : MultiplicativeStructure (monoidStructure M) (familySystem A))

/-- The composition law on the components. -/
theorem component_comp (a b c : M) :
    component σ.mulFirst a b ≫ component σ.mulFirst (a + b) c =
      component σ.mulFirst a (b + c) ≫ eqToHom (congrArg A (add_assoc a b c).symm) := by
  have e₁ : gammaPush (SegalGamma.ofFun ![(1 : Fin 3), 2, 0]).hom.toFun ![a, b, c] = ![a, b] := by
    funext i; fin_cases i <;> simp [gammaPush, SegalGamma.ofFun, Fin.sum_univ_three]
  have e₂ : gammaPush (SegalGamma.ofFun ![(1 : Fin 3), 1, 2]).hom.toFun ![a, b, c] =
      ![a + b, c] := by
    funext i; fin_cases i <;> simp [gammaPush, SegalGamma.ofFun, Fin.sum_univ_three]
  have e₃ : gammaPush (SegalGamma.ofFun ![(1 : Fin 3), 2, 2]).hom.toFun ![a, b, c] =
      ![a, b + c] := by
    funext i; fin_cases i <;> simp [gammaPush, SegalGamma.ofFun, Fin.sum_univ_three]
  have h := congrArg (fun φ => φ.app (SSet.Truncated.HomotopyCategory.mk ![a, b, c])) σ.assoc_first
  have l₁ : gammaPush (SegalGamma.ofFun ![(1 : Fin 2), 0, 0]).hom.toFun ![a, b, c] 0 = a := by
    simp [gammaPush, SegalGamma.ofFun, Fin.sum_univ_three]
  have l₂ : gammaPush (SegalGamma.ofFun ![(1 : Fin 2), 1, 0]).hom.toFun ![a, b, c] 0 = a + b := by
    simp [gammaPush, SegalGamma.ofFun, Fin.sum_univ_three]
  have l₃ : gammaPush (SegalGamma.ofFun ![(1 : Fin 2), 1, 1]).hom.toFun ![a, b, c] 0 =
      a + b + c := by
    simp [gammaPush, SegalGamma.ofFun, Fin.sum_univ_three]
  refine eq_of_conj (congrArg A l₁) (congrArg A l₃.symm) ((congrArg A l₃).trans
    (congrArg A (add_assoc a b c))) ?_
  refine ((comp_conj _ _ _ (congrArg A l₂.symm) (congrArg A l₂) _).symm.trans ?_).trans
    (pullAlong_app σ.mulFirst (p' := ![1, 0, 0]) (q' := ![1, 1, 1]) ![1, 2, 2] (by decide) (by decide)
      ![a, b, c] _ e₃ (congrArg A l₁)
      (congrArg A ((add_assoc a b c).symm.trans l₃.symm)))
  exact (congrArg₂ (· ≫ ·)
    (pullAlong_app σ.mulFirst (p' := ![1, 0, 0]) (q' := ![1, 1, 0]) ![1, 2, 0] (by decide) (by decide)
      ![a, b, c] _ e₁ (congrArg A l₁) (congrArg A l₂.symm)).symm
    (pullAlong_app σ.mulFirst (p' := ![1, 1, 0]) (q' := ![1, 1, 1]) ![1, 1, 2] (by decide) (by decide)
      ![a, b, c] _ e₂ (congrArg A l₂)
      (congrArg A l₃.symm)).symm).trans ((NatTrans.comp_app _ _ _).symm.trans h)

/-- With zero as second element a component is the identity. -/
theorem component_zero (a : M) :
    component σ.mulFirst a 0 = eqToHom (congrArg A (add_zero a).symm) := by
  have e : gammaPush (SegalGamma.ofFun ![(1 : Fin 3)]).hom.toFun ![a] = ![a, 0] := by
    funext i; fin_cases i <;> simp [gammaPush, SegalGamma.ofFun]
  have l : gammaPush (SegalGamma.ofFun ![(1 : Fin 2)]).hom.toFun ![a] 0 = a := by
    simp [gammaPush, SegalGamma.ofFun]
  have h := congrArg (fun φ => φ.app (SSet.Truncated.HomotopyCategory.mk ![a])) σ.unit
  have h' := (pullAlong_app σ.mulFirst (p' := ![1]) (q' := ![1]) ![1] (by decide) (by decide)
    ![a] _ e (congrArg A l) (congrArg A ((add_zero a).trans l.symm))).symm.trans h
  exact eq_eqToHom_of_conj _ _ _ h'

/-- A vertex over itself is joined only by its degenerate edge. -/
theorem map_edge {m : SegalGamma} {x y : ((SSet.truncation 2).obj
      ((((gammaConst 0).obj (AddCommMonCat.of M)).obj m).obj (op (zeroIndex 0)))).obj
        (op ⟨⦋0⦌, by decide⟩)}
    (F : SSet.hoFunctor.obj ((((gammaConst 0).obj (AddCommMonCat.of M)).obj m).obj
      (op (zeroIndex 0))) ⥤ AddCommGrpCat.{u})
    (e : SSet.Truncated.Edge x y) :
    F.map (SSet.Truncated.HomotopyCategory.homMk e) =
      eqToHom (congrArg (fun z => F.obj (SSet.Truncated.HomotopyCategory.mk z)) (edge_eq e)) := by
  obtain rfl := edge_eq e
  obtain rfl : e = SSet.Truncated.Edge.id x := SSet.Truncated.Edge.ext e.src_eq
  rw [SSet.Truncated.HomotopyCategory.homMk_id]
  exact F.map_id _

variable (f : ∀ a b : M, A a ⟶ A (a + b))

/-- The map of local systems with prescribed components. -/
noncomputable def componentMap :
    (LocalSystem.pullback ((monoidStructure M).toUnderlying ![1, 0])).obj (familySystem A) ⟶
      (LocalSystem.pullback ((monoidStructure M).toUnderlying ![1, 1])).obj (familySystem A) :=
  SSet.Truncated.HomotopyCategory.mkNatTrans
    (fun t => eqToHom (congrArg A (push_first t)) ≫ f (t 0) (t 1) ≫
      eqToHom (congrArg A (push_sum t).symm))
    fun x y e => by
      refine (congrArg (· ≫ _) (map_edge _ e)).trans (Eq.trans ?_
        (congrArg (_ ≫ ·) (map_edge _ e)).symm)
      obtain rfl := edge_eq e
      exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem component_componentMap (a b : M) : component (componentMap f) a b = f a b :=
  conj_cancel _ _ _ _ _

variable {f}

/-- Components that compose as the sums do and are identities at zero give a structure. -/
noncomputable def ofComponents
    (hc : ∀ a b c, f a b ≫ f (a + b) c =
      f a (b + c) ≫ eqToHom (congrArg A (add_assoc a b c).symm))
    (hu : ∀ a, f a 0 = eqToHom (congrArg A (add_zero a).symm)) :
    MultiplicativeStructure (monoidStructure M) (familySystem A) where
  mulFirst := componentMap f
  mulSecond := (monoidStructure M).pullAlong ![2, 1] (componentMap f)
  comm := rfl
  assoc_first := by
    refine NatTrans.ext (funext fun X => ?_)
    obtain ⟨v, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : M, v = ![a, b, c] :=
      ⟨v 0, v 1, v 2, funext fun i => by fin_cases i <;> rfl⟩
    have e₁ : gammaPush (SegalGamma.ofFun ![(1 : Fin 3), 2, 0]).hom.toFun ![a, b, c] = ![a, b] := by
      funext i; fin_cases i <;> simp [gammaPush, SegalGamma.ofFun, Fin.sum_univ_three]
    have e₂ : gammaPush (SegalGamma.ofFun ![(1 : Fin 3), 1, 2]).hom.toFun ![a, b, c] =
        ![a + b, c] := by
      funext i; fin_cases i <;> simp [gammaPush, SegalGamma.ofFun, Fin.sum_univ_three]
    have e₃ : gammaPush (SegalGamma.ofFun ![(1 : Fin 3), 2, 2]).hom.toFun ![a, b, c] =
        ![a, b + c] := by
      funext i; fin_cases i <;> simp [gammaPush, SegalGamma.ofFun, Fin.sum_univ_three]
    have l₁ : gammaPush (SegalGamma.ofFun ![(1 : Fin 2), 0, 0]).hom.toFun ![a, b, c] 0 = a := by
      simp [gammaPush, SegalGamma.ofFun, Fin.sum_univ_three]
    have l₂ : gammaPush (SegalGamma.ofFun ![(1 : Fin 2), 1, 0]).hom.toFun ![a, b, c] 0 =
        a + b := by
      simp [gammaPush, SegalGamma.ofFun, Fin.sum_univ_three]
    have l₃ : gammaPush (SegalGamma.ofFun ![(1 : Fin 2), 1, 1]).hom.toFun ![a, b, c] 0 =
        a + b + c := by
      simp [gammaPush, SegalGamma.ofFun, Fin.sum_univ_three]
    refine Eq.trans ((NatTrans.comp_app _ _ _).trans (congrArg₂ (· ≫ ·)
        (pullAlong_app (componentMap f) ![1, 2, 0] (by decide) (by decide) ![a, b, c] _ e₁
          (congrArg A l₁) (congrArg A l₂.symm))
        (pullAlong_app (componentMap f) ![1, 1, 2] (by decide) (by decide) ![a, b, c] _ e₂
          (congrArg A l₂) (congrArg A l₃.symm))))
      (Eq.trans ?_ (pullAlong_app (componentMap f) ![1, 2, 2] (by decide) (by decide) ![a, b, c]
        _ e₃ (congrArg A l₁) (congrArg A ((add_assoc a b c).symm.trans l₃.symm))).symm)
    refine (comp_conj _ _ _ (congrArg A l₂.symm) (congrArg A l₂) _).trans ?_
    rw [component_componentMap, component_componentMap]
    refine (congrArg (fun t => _ ≫ t ≫ _) (hc a b c)).trans ?_
    exact (conj_absorb _ _ _ _ _).trans (by rw [← component_componentMap f a (b + c)]; rfl)
  unit := by
    refine NatTrans.ext (funext fun X => ?_)
    obtain ⟨v, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨a, rfl⟩ : ∃ a : M, v = ![a] := ⟨v 0, funext fun i => by fin_cases i; rfl⟩
    have e : gammaPush (SegalGamma.ofFun ![(1 : Fin 3)]).hom.toFun ![a] = ![a, 0] := by
      funext i; fin_cases i <;> simp [gammaPush, SegalGamma.ofFun]
    have l : gammaPush (SegalGamma.ofFun ![(1 : Fin 2)]).hom.toFun ![a] 0 = a := by
      simp [gammaPush, SegalGamma.ofFun]
    refine (pullAlong_app (componentMap f) ![1] (by decide) (by decide) ![a] _ e (congrArg A l)
      (congrArg A ((add_zero a).trans l.symm))).trans ?_
    exact conj_eq_id ((component_componentMap f a 0).trans (hu a)) _ _

/-- A family of groups on `M` is multiplicative exactly by maps `A a ⟶ A (a + b)` that compose as
the sums do and are identities for `b = 0`. -/
theorem exists_component_iff (f : ∀ a b : M, A a ⟶ A (a + b)) :
    (∃ σ : MultiplicativeStructure (monoidStructure M) (familySystem A),
        ∀ a b, component σ.mulFirst a b = f a b) ↔
      (∀ a b c, f a b ≫ f (a + b) c =
        f a (b + c) ≫ eqToHom (congrArg A (add_assoc a b c).symm)) ∧
      ∀ a, f a 0 = eqToHom (congrArg A (add_zero a).symm) := by
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨fun a b c => by simpa only [h] using component_comp σ a b c,
      fun a => (h a 0).symm.trans (component_zero σ a)⟩
  · rintro ⟨hc, hu⟩
    exact ⟨ofComponents hc hu, component_componentMap f⟩

/-- Maps that do not depend on the elements give a structure exactly when they are identities:
neither zero nor another idempotent does. -/
theorem exists_constant_component_iff {G : AddCommGrpCat.{u}} (p : G ⟶ G) :
    (∃ σ : MultiplicativeStructure (monoidStructure M) (familySystem fun _ : M => G),
        ∀ a b, component σ.mulFirst a b = p) ↔ p = 𝟙 G := by
  refine (exists_component_iff (A := fun _ : M => G) fun _ _ => p).trans ⟨fun h => ?_, ?_⟩
  · simpa using h.2 0
  · rintro rfl
    simp

/-- A character of `M` by endomorphisms of a group gives a structure, which is not constant when
the character is not trivial: the first component is moved by the value at the second factor. -/
theorem exists_component_character {G : AddCommGrpCat.{u}} (χ : M → End G)
    (hadd : ∀ b c, χ (b + c) = χ c * χ b) (hzero : χ 0 = 1) :
    ∃ σ : MultiplicativeStructure (monoidStructure M) (familySystem fun _ : M => G),
      ∀ a b, component σ.mulFirst a b = χ b :=
  (exists_component_iff (A := fun _ : M => G) fun _ b => χ b).2
    ⟨fun _ b c => by simp [hadd, End.mul_def], fun _ => by simpa using hzero⟩

/-- A family that vanishes at `a + b` and not at `a`, for an invertible `b`, is not
multiplicative: the identity of `A a` would factor through zero. -/
theorem isEmpty_of_vanishing {a b c : M} (hbc : b + c = 0) [Subsingleton (A (a + b))]
    [Nontrivial (A a)] :
    IsEmpty (MultiplicativeStructure (monoidStructure M) (familySystem A)) := by
  refine ⟨fun σ => ?_⟩
  have hz : ∀ d : M, d = 0 → ∃ h : A a = A (a + d), component σ.mulFirst a d = eqToHom h := by
    rintro d rfl
    exact ⟨_, component_zero σ a⟩
  obtain ⟨e, he⟩ := hz _ hbc
  have h := component_comp σ a b c
  rw [he, eqToHom_trans] at h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (A a)
  apply hxy
  have hx := congrArg (fun t => (eqToHom (by rw [add_assoc, hbc, add_zero] :
    A (a + b + c) = A a)).hom (t.hom x)) h
  have hy := congrArg (fun t => (eqToHom (by rw [add_assoc, hbc, add_zero] :
    A (a + b + c) = A a)).hom (t.hom y)) h
  simp only [← AddCommGrpCat.comp_apply, Category.assoc, eqToHom_trans, eqToHom_refl,
    AddCommGrpCat.id_apply] at hx hy
  rw [← hx, ← hy]
  simp only [AddCommGrpCat.comp_apply]
  rw [Subsingleton.elim ((component σ.mulFirst a b).hom x) ((component σ.mulFirst a b).hom y)]

end Monoid

/-- The integers at `0` and the zero group at `1`, on `ℤ/2`, form no multiplicative local system. -/
theorem exists_isEmpty_multiplicativeStructure :
    ∃ A : ZMod 2 → AddCommGrpCat.{0},
      IsEmpty (MultiplicativeStructure (monoidStructure (ZMod 2)) (familySystem A)) := by
  refine ⟨fun x => if x = 0 then AddCommGrpCat.of ℤ else AddCommGrpCat.of PUnit, ?_⟩
  have : Subsingleton ((if (0 : ZMod 2) + 1 = 0 then AddCommGrpCat.of ℤ
      else AddCommGrpCat.of PUnit : AddCommGrpCat.{0}) : Type) := by
    rw [if_neg (by decide)]
    exact inferInstanceAs (Subsingleton PUnit)
  have : Nontrivial ((if (0 : ZMod 2) = 0 then AddCommGrpCat.of ℤ
      else AddCommGrpCat.of PUnit : AddCommGrpCat.{0}) : Type) := by
    rw [if_pos rfl]
    exact inferInstanceAs (Nontrivial ℤ)
  exact isEmpty_of_vanishing (a := (0 : ZMod 2)) (b := 1) (c := 1) (by decide)

/-- On the natural numbers, doubling at each step is a multiplicative structure that is not
constant: its component at `(a, b)` multiplies by `2 ^ b`. -/
theorem exists_doubling :
    ∃ σ : MultiplicativeStructure (monoidStructure ℕ) (familySystem fun _ : ℕ => AddCommGrpCat.of ℤ),
      ∀ a b : ℕ, (component σ.mulFirst a b).hom (1 : ℤ) = (2 : ℤ) ^ b := by
  obtain ⟨σ, hσ⟩ := exists_component_character (M := ℕ) (G := AddCommGrpCat.of ℤ)
    (fun b => AddCommGrpCat.ofHom (AddMonoidHom.mulLeft ((2 : ℤ) ^ b)))
    (fun b c => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => by
      change (2 : ℤ) ^ (b + c) * x = (2 : ℤ) ^ c * ((2 : ℤ) ^ b * x)
      rw [pow_add]; ring))
    (AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => by
      change (2 : ℤ) ^ 0 * x = x
      rw [pow_zero, one_mul]))
  exact ⟨σ, fun a b => by rw [hσ]; exact mul_one _⟩

end MultiplicativeStructureSanity

end HigherCat
