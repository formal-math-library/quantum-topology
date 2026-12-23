import Canon.AlgebraicTopology.Operad.Free
import Canon.AlgebraicTopology.Operad.Monad
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

universe u

open CategoryTheory Opposite HomotopicalAlgebra Simplicial

namespace OperadFreeSanity

/-- The commutative operad, every `C(j)` a point. -/
def comm : Operad.{0} where
  ops _ := PUnit
  one := ()
  relabel _ _ := ()
  comp _ _ _ := ()
  continuous_relabel _ := continuous_const
  continuous_comp _ := continuous_const
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp _ := rfl
  comp_one _ := rfl
  comp_assoc _ _ _ _ _ := rfl
  comp_relabel_left _ _ _ _ := rfl
  comp_relabel_right _ _ _ _ _ := rfl

instance (n : ℕ) : DiscreteTopology (comm.ops n) := inferInstanceAs (DiscreteTopology PUnit)

/-- `C(n) = ∗` for `n ≤ 1` and `∅` otherwise. -/
def InitOps (n : ℕ) : Type := PLift (n ≤ 1)

instance (n : ℕ) : TopologicalSpace (InitOps n) := ⊥

instance (n : ℕ) : DiscreteTopology (InitOps n) := ⟨rfl⟩

/-- The initial operad: only the unit and the point of `C(0)`, discrete. -/
def initOp : Operad.{0} where
  ops := InitOps
  uniqueZero := { default := ⟨Nat.zero_le 1⟩, uniq := fun _ => rfl }
  one := ⟨le_refl 1⟩
  relabel e c := ⟨by
    have h1 := Fintype.card_congr e
    have h2 := PLift.down c
    simp only [Fintype.card_fin] at h1
    omega⟩
  comp js c d := ⟨by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (PLift.down c) with h | h
    · subst h; simp
    · subst h; simpa using PLift.down (d 0)⟩
  continuous_relabel _ := continuous_of_discreteTopology
  continuous_comp _ := continuous_of_discreteTopology
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp _ := rfl
  comp_one _ := rfl
  comp_assoc _ _ _ _ _ := rfl
  comp_relabel_left _ _ _ _ := rfl
  comp_relabel_right _ _ _ _ _ := rfl

instance (n : ℕ) : DiscreteTopology (initOp.ops n) :=
  inferInstanceAs (DiscreteTopology (InitOps n))

/-- The unique operad map `initOp → comm`, of unreduced operads. -/
def initToComm : initOp.toUnreducedOperad.Hom comm.toUnreducedOperad :=
  ⟨fun _ => ⟨fun _ => (), continuous_const⟩, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

instance (n : ℕ) : DiscreteTopology (comm.toUnreducedOperad.ops n) :=
  inferInstanceAs (DiscreteTopology PUnit)

instance (n : ℕ) : DiscreteTopology (initOp.toUnreducedOperad.ops n) :=
  inferInstanceAs (DiscreteTopology (InitOps n))

/-- Based injective operations `f : ℕⁿ → ℕ`, `f(0, …, 0) = 0`. -/
def InjOps (n : ℕ) : Type := {f : (Fin n → ℕ) → ℕ // Function.Injective f ∧ f (fun _ => 0) = 0}

instance (n : ℕ) : TopologicalSpace (InjOps n) := ⊥

instance (n : ℕ) : DiscreteTopology (InjOps n) := ⟨rfl⟩

/-- The discrete operad of based injective operations on `(ℕ, 0)`. -/
def injOperad : Operad.{0} where
  ops := InjOps
  uniqueZero := { default := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _, rfl⟩
                  uniq := fun f => Subtype.ext <| funext fun y => by
                    rw [Subsingleton.elim y fun _ => 0]; exact f.2.2 }
  one := ⟨fun y => y 0, fun y z h => funext fun i => by rw [Subsingleton.elim i 0]; exact h, rfl⟩
  relabel e f := ⟨fun y => f.1 (y ∘ e), fun y z h => by
    have := f.2.1 h
    funext i; simpa using congrFun this (e.symm i), f.2.2⟩
  comp js f g := ⟨fun y => f.1 fun i => (g i).1 fun l => y (finSigmaFinEquiv ⟨i, l⟩),
    fun y z h => by
      have h1 := f.2.1 h
      funext m
      obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective m
      exact congrFun ((g i).2.1 (congrFun h1 i)) l,
    by simp only [(g _).2.2]; exact f.2.2⟩
  continuous_relabel _ := continuous_of_discreteTopology
  continuous_comp _ := continuous_of_discreteTopology
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp _ := rfl
  comp_one c := Subtype.ext <| funext fun y => by congr 1
  comp_assoc _ _ _ _ _ := Subtype.ext <| funext fun y => by
    simp only [Equiv.coe_trans, Function.comp_apply, Equiv.symm_apply_apply,
      Equiv.sigmaCongrRight_apply, Equiv.sigmaCongrLeft_apply]; rfl
  comp_relabel_left _ _ _ _ := Subtype.ext <| funext fun y => by
    simp only [Equiv.coe_trans, Function.comp_apply, Equiv.symm_apply_apply,
      Equiv.sigmaCongrLeft_apply]; rfl
  comp_relabel_right _ _ _ _ _ := Subtype.ext <| funext fun y => by
    simp only [Equiv.coe_trans, Function.comp_apply, Equiv.symm_apply_apply,
      Equiv.sigmaCongrRight_apply]; rfl

/-- The Cantor pairing `(y₀, y₁) ↦ ⟨y₀, y₁⟩` as an element of `injOperad(2)`. -/
def pairOp : injOperad.ops 2 :=
  ⟨fun y => Nat.pair (y 0) (y 1), fun y z hyz => by
    obtain ⟨h0, h1⟩ := Prod.ext_iff.1 (congrArg Nat.unpair hyz)
    simp only [Nat.unpair_pair] at h0 h1
    funext i
    match i with
    | 0 => exact h0
    | 1 => exact h1, rfl⟩

/-- `C` with every `C(j)` retopologized indiscretely. -/
def indiscrete (C : Operad.{u}) : Operad.{u} :=
  { C with top := fun _ => ⊤, continuous_relabel := fun _ => continuous_top,
           continuous_comp := fun _ => continuous_top }

/-- `C` as a `G`-operad for the trivial group acting trivially. -/
def trivialG (C : Operad.{u}) : GOperad.{u} PUnit.{1} where
  toOperad := C
  action _ := { smul := fun _ c => c, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  continuous_smul _ := continuous_snd
  smul_one _ := rfl
  smul_relabel _ _ _ _ _ := rfl
  smul_comp _ _ _ _ _ := rfl

/-- The levelwise-constant `Σ`-object on `Σₙ`-sets `X n`. -/
def constSigma (X : ℕ → Type) [∀ n, MulAction (Equiv.Perm (Fin n)) (X n)] :
    ActionSigmaObject SSet.{0} := fun n =>
  { V := (Functor.const SimplexCategoryᵒᵖ).obj (X n)
    ρ := { toFun := fun σ => (Functor.const SimplexCategoryᵒᵖ).map (TypeCat.ofHom (σ • ·))
           map_one' := SSet.hom_ext fun _ => by
             ext x; exact one_smul (Equiv.Perm (Fin n)) (show X n from x)
           map_mul' := fun σ τ => SSet.hom_ext fun _ => by
             ext x; exact mul_smul σ τ (show X n from x) } }

/-- The point, as a simplicial set. -/
def ptSSet : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj PUnit

/-- The empty simplicial set. -/
def emptySSet : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty

/-- The `Σ`-object with every `A[n]` a point, `Σₙ` acting trivially. -/
def trivPt : ActionSigmaObject SSet.{0} := fun n => Action.trivial (Equiv.Perm (Fin n)) ptSSet

/-- The empty `Σ`-object. -/
def trivEmpty : ActionSigmaObject SSet.{0} :=
  fun n => Action.trivial (Equiv.Perm (Fin n)) emptySSet

/-- The constant simplicial operad on a discrete unreduced operad. -/
def const (C : UnreducedOperad.{u}) [∀ n, DiscreteTopology (C.ops n)] : SimplicialOperad.{u} where
  level _ := C
  discrete _ _ := inferInstance
  map _ := ⟨fun _ => .id _, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  map_id _ _ _ := rfl
  map_comp _ _ _ _ := rfl

/-- The constant map of constant simplicial operads. -/
def constHom {C D : UnreducedOperad.{u}} [∀ n, DiscreteTopology (C.ops n)]
    [∀ n, DiscreteTopology (D.ops n)] (f : C.Hom D) : const C ⟶ const D :=
  ({ app := fun _ => f, naturality := fun _ _ _ => rfl } : SimplicialOperad.Hom _ _)

/-- The identity of a space is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_id (X : Type u) [TopologicalSpace X] :
    (ContinuousMap.id X).IsWeakHomotopyEquiv := by
  refine ⟨?_, fun n x => ⟨?_, ?_⟩⟩
  · convert Function.bijective_id
    funext q
    rcases q with ⟨a⟩
    rfl
  · rintro ⟨a⟩ ⟨b⟩ hab
    exact hab
  · rintro ⟨b⟩
    exact ⟨Quot.mk _ b, rfl⟩

/-- In the associative operad, relabelling along `σ` is left multiplication by `σ`. -/
theorem associative_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : Operad.associative.ops n) :
    Operad.associative.relabel σ o = (show Operad.associative.ops n from σ) * o :=
  Equiv.Perm.ext_ofFn (by
    simp only [Operad.associative, Equiv.Perm.ofFn_ofWord, List.map_ofFn]
    rfl)

theorem swap_ne_one : Equiv.swap (0 : Fin 2) 1 ≠ 1 := fun h => by
  have := congrArg (fun f : Equiv.Perm (Fin 2) => f 0) h
  simp at this

/-- The realization of a simplicial set with no simplices is empty. -/
theorem isEmpty_realize (X : SSet.{0}) (hX : ∀ k, IsEmpty (X.obj k)) :
    IsEmpty (SSet.toTop.obj X) := by
  let g : X ⟶ TopCat.toSSet.obj (TopCat.of PEmpty) :=
    { app := fun k => TypeCat.ofHom fun x => ((hX k).false x).elim
      naturality := fun _ _ _ => by ext x; exact ((hX _).false x).elim }
  exact ⟨fun z => PEmpty.elim (((sSetTopAdj.homEquiv X (TopCat.of PEmpty)).symm g).hom z)⟩

/-- `Σₙ` acting on itself by left multiplication (levelwise constant) is a `Σ`-free `Σ`-object. -/
theorem isSigmaFree_perm : ActionSigmaObject.IsSigmaFree (constSigma fun n => Equiv.Perm (Fin n)) :=
  fun n _ σ (x : Equiv.Perm (Fin n)) h =>
    mul_right_cancel ((show σ * x = x from h).trans (one_mul x).symm)

/-- `Σₙ` permuting `{0, …, n-1}` acts faithfully but not freely (`(0 1)` fixes `2` in `Σ₃`): this
`Σ`-object is not `Σ`-free. -/
theorem not_isSigmaFree_fin : ¬ ActionSigmaObject.IsSigmaFree (constSigma fun n => Fin n) :=
    fun h => by
  have hfix : Equiv.swap (0 : Fin 3) 1 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h1 := h 3 (op ⦋0⦌) (Equiv.swap 0 1) (show Fin 3 from 2) hfix
  have := congrArg (fun f : Equiv.Perm (Fin 3) => f 0) h1
  simp at this

/-- A simplicial operad is `Σ`-free iff every operad `A_m` is `Σ`-free (free `Σₙ`-actions). -/
theorem isSigmaFree_iff_level (A : SimplicialOperad.{u}) :
    A.IsSigmaFree ↔ ∀ m n (g : Equiv.Perm (Fin n)) (c : (A.level m).ops n),
      (A.level m).relabel g c = c → g = 1 :=
  ⟨fun h m n g c hc => h n m g c hc, fun h n m g c hc => h m n g c hc⟩

/-- Degenerate case: the empty `Σ`-object is `Σ`-free (vacuously). -/
theorem isSigmaFree_trivEmpty : trivEmpty.IsSigmaFree := fun _ _ _ x => PEmpty.elim x

/-- Degenerate case: the constant point `Σ`-object is not `Σ`-free (`(0 1)` fixes the point). -/
theorem not_isSigmaFree_trivPt : ¬ trivPt.IsSigmaFree := fun h =>
  swap_ne_one (h 2 (op ⦋0⦌) _ PUnit.unit rfl)

/-- `injOperad` is `Σ`-free in May's sense (helper for the next propositions). -/
theorem isSigmaFree_injOperad : injOperad.IsSigmaFree := fun n g c h => by
  ext i
  let y : Fin n → ℕ := fun k => k
  have h1 : c.1 (y ∘ g) = c.1 y := congrArg (fun d : injOperad.ops n => d.1 y) h
  exact congrFun (c.2.1 h1) i

/-- Positive instance: the discrete operad of based injections (trivial `G`) is `Σ`-free in the
sense of LMS, with `C(2)` nonempty. -/
theorem isSigmaFree_trivialG_inj :
    (trivialG injOperad).IsSigmaFree ∧ Nonempty (injOperad.ops 2) := by
  refine ⟨fun j c => ⟨{c}, ?_, rfl, fun σ hσ => ?_⟩, ⟨pairOp⟩⟩
  · exact isOpen_discrete ({c} : Set (InjOps j))
  · rw [Set.image_singleton, Set.disjoint_singleton]
    exact fun h => hσ (isSigmaFree_injOperad j σ c h)

/-- A free action is not enough: indiscrete `injOperad` has `Σⱼ` acting freely but the orbit map
`C(2) → C(2)/Σ₂` is not a principal bundle, so it is not `Σ`-free in the sense of LMS. -/
theorem not_isSigmaFree_indiscrete : (indiscrete injOperad).IsSigmaFree ∧
    ¬ (trivialG (indiscrete injOperad)).IsSigmaFree := by
  refine ⟨isSigmaFree_injOperad, fun h => ?_⟩
  obtain ⟨V, hV, hc, hd⟩ := h 2 pairOp
  have hV' : V = Set.univ := ((TopologicalSpace.isOpen_top_iff V).1 hV).resolve_left
    (Set.nonempty_of_mem hc).ne_empty
  subst hV'
  exact Set.disjoint_left.1 (hd _ swap_ne_one) (Set.mem_image_of_mem _ (Set.mem_univ pairOp))
    (Set.mem_univ _)

/-- `Σ`-free in the sense of LMS implies `Σ`-free in May's sense (free action). -/
theorem isSigmaFree_toOperad {G : Type*} [Group G] [TopologicalSpace G] (C : GOperad.{u} G)
    (h : C.IsSigmaFree) : C.toOperad.IsSigmaFree := fun j σ c hc => by
  by_contra hσ
  obtain ⟨V, -, hcV, hd⟩ := h j c
  exact Set.disjoint_left.1 (hd σ hσ) ⟨c, hcV, hc⟩ hcV

/-- The commutative operad is not `Σ`-free in the sense of LMS. -/
theorem not_isSigmaFree_comm : ¬ (trivialG comm).IsSigmaFree := fun h =>
  swap_ne_one (isSigmaFree_toOperad _ h 2 (Equiv.swap 0 1) () rfl)

/-- A point of the realization of `(const comm)[2]`. -/
noncomputable def ptRealize : SSet.toTop.obj ((const comm.toUnreducedOperad).arity 2) :=
  (SSet.toTop.map (SSet.yonedaEquiv.symm
    (show ((const comm.toUnreducedOperad).arity 2).obj (op ⦋0⦌) from ()))).hom default

/-- The map `initOp → comm` of constant simplicial operads is an isomorphism in arities `0, 1` but
`∅ → ∗` in arity `2`, so it is not a weak equivalence (the unbased `π₀` condition sees it). -/
theorem not_weakEquivalence_initToComm :
    ¬ weakEquivalences SimplicialOperad.{0} (constHom initToComm) := fun h => by
  obtain ⟨x, -⟩ := (h 2).1.2 (ZerothHomotopy.mk ptRealize)
  have : IsEmpty (SSet.toTop.obj ((const initOp.toUnreducedOperad).arity 2)) :=
    isEmpty_realize _ fun _ => ⟨fun c => absurd (PLift.down c) (by norm_num)⟩
  obtain ⟨z, -⟩ := ZerothHomotopy.mk_surjective x
  exact isEmptyElim z

/-- The identity of a simplicial operad is a free map (no generators). -/
theorem isFree_id (A : SimplicialOperad.{u}) : SimplicialOperad.Hom.IsFree (𝟙 A) := by
  refine ⟨fun _ _ => ∅, ⟨fun _ _ _ _ hx => False.elim hx, fun _ _ _ _ hx => False.elim hx⟩,
    fun m D g h _ => ⟨g, ⟨fun _ _ => rfl, fun _ x => False.elim x.2⟩, ?_⟩⟩
  rintro ⟨φa, _, _, _⟩ ⟨hφ, -⟩
  obtain ⟨ga, _, _, _⟩ := g
  congr 1
  funext k
  ext a
  exact hφ k a

/-- `initOp → comm` (constant) is not a free map: a `Σ`-free `X ⊆ comm` is empty in arities `≥ 2`,
and there is no operad map `comm → initOp` extending the identity of `initOp`. -/
theorem not_isFree_initToComm : ¬ SimplicialOperad.Hom.IsFree (constHom initToComm) := by
  rintro ⟨X, hX, hU⟩
  have hle : ∀ k (x : X (op ⦋0⦌) k), k ≤ 1 := fun k x => by
    by_contra hk
    have h1 := (hX.1 (op ⦋0⦌) k (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) x.1 x.2).2 rfl
    have := congrArg (fun f : Equiv.Perm (Fin k) => f ⟨0, by omega⟩) h1
    simp at this
  obtain ⟨φ, -, -⟩ := hU (op ⦋0⦌) initOp.toUnreducedOperad
    ⟨fun _ => .id _, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    (fun k x => ⟨hle k x⟩) (fun _ _ _ _ _ => rfl)
  exact absurd (PLift.down (φ.app 2 ())) (by norm_num)

/-- Identities are weak equivalences: `|𝟙 A[n]|` is the identity of `|A[n]|`. -/
theorem weakEquivalence_id (A : SimplicialOperad.{u}) :
    weakEquivalences SimplicialOperad.{u} (𝟙 A) :=
  fun n => by
    have : SimplicialOperad.Hom.arity (𝟙 A) n = 𝟙 (A.arity n) := rfl
    rw [this, SSet.toTop.map_id]
    exact isWeakHomotopyEquiv_id _

/-- Identities are cofibrations (free maps, hence retracts of free maps). -/
theorem cofibration_id (A : SimplicialOperad.{u}) : cofibrations SimplicialOperad.{u} (𝟙 A) :=
  MorphismProperty.le_retracts _ _ (isFree_id A)

/-- The fibrations of simplicial operads are, by definition, the maps with the right lifting
property against the trivial cofibrations (`W ∩ C`). -/
theorem fibrations_eq :
    fibrations SimplicialOperad.{u} = (trivialCofibrations SimplicialOperad.{u}).rlp := rfl

/-- Every fibration lifts against every trivial cofibration. -/
theorem hasLiftingProperty_of_fibration {A B X Y : SimplicialOperad.{u}} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : trivialCofibrations SimplicialOperad.{u} i) (hp : fibrations SimplicialOperad.{u} p) :
    HasLiftingProperty i p := hp i hi

/-- Isomorphisms are fibrations. -/
theorem fibration_of_isIso {X Y : SimplicialOperad.{u}} (p : X ⟶ Y) [IsIso p] :
    fibrations SimplicialOperad.{u} p := fun _ _ _ _ => inferInstance

/-- `Sing 𝒜` is `Σ`-free iff every `Σₙ` acts freely on `𝒜(n)`: a fixed singular simplex is fixed at
every point of the nonempty `|Δ[m]|`, and a fixed operation `a` gives the fixed vertex `const a`. -/
theorem sing_isSigmaFree_iff (𝒜 : UnreducedOperad.{u}) :
    (SimplicialOperad.sing 𝒜).IsSigmaFree ↔
      ∀ n (σ : Equiv.Perm (Fin n)) (a : 𝒜.ops n), 𝒜.relabel σ a = a → σ = 1 := by
  rw [isSigmaFree_iff_level]
  refine ⟨fun h n σ a ha => h (op ⦋0⦌) n σ (ContinuousMap.const _ a)
    (ContinuousMap.ext fun _ => ha), fun h m n σ x hx => ?_⟩
  obtain ⟨t⟩ : Nonempty (SimplexCategory.toTop.{u}.obj m.unop) := inferInstance
  exact h n σ ((show SimplicialOperad.SingOps 𝒜 m n from x) t)
    (congrArg (fun y : SimplicialOperad.SingOps 𝒜 m n => y t) hx)

/-- Non-instance: `Sing Com` is not `Σ`-free (`(0 1)` fixes the point of `Com(2)`). -/
theorem not_isSigmaFree_sing_comm : ¬ (SimplicialOperad.sing comm.toUnreducedOperad).IsSigmaFree :=
  fun h => swap_ne_one ((sing_isSigmaFree_iff _).1 h 2 _ () rfl)

/-- Each component of `singArity 𝒜 n : (Sing 𝒜)[n] ⟶ TopCat.toSSet 𝒜(n)` is a bijection: an
`m`-simplex of `(Sing 𝒜)[n]` is exactly a singular `m`-simplex `|Δ[m]| → 𝒜(n)`. -/
theorem singArity_app_bijective (𝒜 : UnreducedOperad.{u}) (n : ℕ) (m : SimplexCategoryᵒᵖ) :
    Function.Bijective ((SimplicialOperad.singArity 𝒜 n).app m) :=
  ⟨fun _ _ h => ContinuousMap.ext fun t => congrArg (fun f => (ULift.down f).hom t) h,
    fun ⟨f⟩ => ⟨(show C(_, _) from f.hom), rfl⟩⟩

/-- `singArity 𝒜 n` is an isomorphism `(Sing 𝒜)[n] ≅ TopCat.toSSet 𝒜(n)`. -/
theorem isIso_singArity (𝒜 : UnreducedOperad.{u}) (n : ℕ) :
    IsIso (SimplicialOperad.singArity 𝒜 n) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun m =>
    (isIso_iff_bijective _).2 (singArity_app_bijective 𝒜 n m)

/-- An `A∞`-operad (Rezk §12.1) has free `Σₙ`-actions: `π₀𝒜(n) ≅ Σₙ` carries relabelling to left
multiplication. -/
theorem isSigmaFree_of_isAInfinity (A : UnreducedOperad.{u}) (h : A.IsAInfinity) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (a : A.ops n) (ha : A.relabel σ a = a) : σ = 1 := by
  obtain ⟨⟨φ, -, hrel, -⟩, -⟩ := h
  have h1 := hrel σ a
  rw [ha, associative_relabel] at h1
  exact mul_eq_right.mp h1.symm

/-- The commutative operad is not an `A∞`-operad. -/
theorem not_isAInfinity_comm : ¬ comm.toUnreducedOperad.IsAInfinity := fun h =>
  swap_ne_one (isSigmaFree_of_isAInfinity _ h 2 _ () rfl)

/-- Positive instance: the (discrete) associative operad `Ass` is an `A∞`-operad. -/
theorem isAInfinity_associative : Operad.associative.toUnreducedOperad.IsAInfinity := by
  have : ∀ n, DiscreteTopology (Operad.associative.toUnreducedOperad.ops n) := fun _ => ⟨rfl⟩
  have hj : ∀ n (a b : Operad.associative.toUnreducedOperad.ops n), Joined a b → a = b :=
    fun _ a b ⟨γ⟩ => by
      simpa using PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  let φ : ∀ n, ZerothHomotopy (Operad.associative.toUnreducedOperad.ops n) ≃
      Operad.associative.ops n := fun n =>
    { toFun := Quotient.lift id fun a b h => hj n a b h
      invFun := ZerothHomotopy.mk
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨⟨φ, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩, fun n c => ?_⟩
  have : Unique (pathComponent c) :=
    { default := ⟨c, mem_pathComponent_self c⟩
      uniq := fun x => Subtype.ext (hj n _ _ x.2).symm }
  infer_instance

/-- In an `A∞`-operad every loop of operations is null-homotopic (path components are
contractible, not merely nonempty). -/
theorem homotopic_refl_of_isAInfinity (A : UnreducedOperad.{u}) (h : A.IsAInfinity) (n : ℕ)
    (c : A.ops n) (γ : Path c c) : γ.Homotopic (Path.refl c) := by
  have := h.2 n c
  have hγ : ∀ t, γ t ∈ pathComponent c := fun t =>
    ⟨{ toFun := fun s => γ (s * t)
       continuous_toFun := by fun_prop
       source' := by simp
       target' := by simp }⟩
  let γ' : Path (⟨c, mem_pathComponent_self c⟩ : pathComponent c)
      ⟨c, mem_pathComponent_self c⟩ :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  exact (SimplyConnectedSpace.paths_homotopic γ' (Path.refl _)).map
    ⟨Subtype.val, continuous_subtype_val⟩

instance (n : ℕ) : DiscreteTopology (Operad.associative.toUnreducedOperad.ops n) := ⟨rfl⟩

/-- The power operad `C^I`, every structure map coordinatewise. -/
def powOp (C : UnreducedOperad.{u}) (I : Type) : UnreducedOperad.{u} where
  ops n := I → C.ops n
  top _ := Pi.topologicalSpace
  one _ := C.one
  relabel e c i := C.relabel e (c i)
  comp js c d i := C.comp js (c i) fun l => d l i
  continuous_relabel e := continuous_pi fun i =>
    (C.continuous_relabel e).comp (continuous_apply i)
  continuous_comp js := continuous_pi fun i => by
    change Continuous ((fun p : C.ops _ × (∀ l, C.ops (js l)) => C.comp js p.1 p.2) ∘
      fun a : (I → C.ops _) × (∀ l, I → C.ops (js l)) => (a.1 i, fun l => a.2 l i))
    exact (C.continuous_comp js).comp (by fun_prop)
  relabel_refl c := funext fun i => C.relabel_refl (c i)
  relabel_trans e f c := funext fun i => C.relabel_trans e f (c i)
  one_comp c := funext fun i => C.one_comp (c i)
  comp_one c := funext fun i => C.comp_one (c i)
  comp_assoc js ls c d e := funext fun i =>
    C.comp_assoc js ls (c i) (fun l => d l i) fun m => e m i
  comp_relabel_left e js c d := funext fun i => C.comp_relabel_left e js (c i) fun l => d l i
  comp_relabel_right js js' τ c d := funext fun i =>
    C.comp_relabel_right js js' τ (c i) fun l => d l i

/-- The Barratt–Eccles simplicial operad `E(Ass)`: `E_m(n) = Σₙ^{[m]}` with the associative
operad's structure coordinatewise, `θ^*` reindexing along `θ : [m'] → [m]`, so `E[n]` is the nerve
of the chaotic groupoid on `Σₙ` (the standard `Σ`-free `E∞` simplicial operad). -/
def barrattEccles : SimplicialOperad.{0} where
  level m := powOp Operad.associative.toUnreducedOperad (Fin (m.unop.len + 1))
  discrete m n := inferInstanceAs
    (DiscreteTopology (Fin (m.unop.len + 1) → Operad.associative.toUnreducedOperad.ops n))
  map θ := ⟨fun _ => ⟨fun c j => c (θ.unop.toOrderHom j),
    continuous_pi fun _ => continuous_apply _⟩, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  map_id _ _ _ := rfl
  map_comp _ _ _ _ := rfl

/-- `E(Ass)` is not constant: the faces `d₀, d₁ : E_1(2) → E_0(2)` differ on the edge
`(1, (0 1))`. -/
theorem barrattEccles_faces_ne : ∃ x : (barrattEccles.level (op ⦋1⦌)).ops 2,
    (barrattEccles.map (SimplexCategory.δ (n := 0) 0).op).app 2 x ≠
      (barrattEccles.map (SimplexCategory.δ (n := 0) 1).op).app 2 x :=
  ⟨fun i : Fin 2 => if i = 0 then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1,
    fun h => swap_ne_one (congrFun h 0 : _)⟩

/-- `E(Ass)` is `Σ`-free: `Σₙ` acts on `Σₙ^{[m]}` by left multiplication in each coordinate. -/
theorem barrattEccles_isSigmaFree : barrattEccles.IsSigmaFree :=
  (isSigmaFree_iff_level _).2 fun _ n σ c hc =>
    isSigmaFree_of_isAInfinity _ isAInfinity_associative n σ (c 0) (congrFun hc 0)

/-- The diagonal `const(Ass) → E(Ass)`, `c ↦ (c, …, c)` in every level: a map of simplicial
operads (constant tuples are fixed by reindexing), the inclusion of the vertices-as-degenerate
simplices of the chaotic nerves. -/
def diagAss :
    SimplicialOperad.Hom (const Operad.associative.toUnreducedOperad) barrattEccles where
  app _ := ⟨fun _ => ⟨fun c _ => c, continuous_pi fun _ => continuous_id⟩, rfl,
    fun _ _ => rfl, fun _ _ _ => rfl⟩
  naturality _ _ _ := rfl

/-- The diagonal is not the map to a terminal operad: it is injective in every level and arity,
and its codomain `E_1(2) = Σ₂ × Σ₂` has an off-diagonal element `(1, (0 1))`. -/
theorem diagAss_nondegenerate :
    (∀ m n, Function.Injective ((SimplicialOperad.Hom.app diagAss m).app n)) ∧
      ∃ x : (barrattEccles.level (op ⦋1⦌)).ops 2, ∀ c,
        (SimplicialOperad.Hom.app diagAss (op ⦋1⦌)).app 2 c ≠ x :=
  ⟨fun _ _ _ _ h => congrFun h 0,
    ⟨fun i : Fin 2 => if i = 0 then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1,
    fun c h => by
      have h' := (congrFun h 0).symm.trans (congrFun h 1)
      simp at h'
      exact swap_ne_one h'.symm⟩⟩

end OperadFreeSanity
