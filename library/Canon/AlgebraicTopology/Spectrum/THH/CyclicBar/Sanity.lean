import Canon.AlgebraicTopology.Spectrum.THH.CyclicBar
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.AlternatingConst
import Mathlib.RepresentationTheory.Homological.Resolution
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe u v w

open CategoryTheory MonoidalCategory Opposite Simplicial

noncomputable section

/-- The symmetric group on three letters, discrete. -/
abbrev Perm3 : Type := Equiv.Perm (Fin 3)

/-- The discrete topology on `Perm3`. -/
instance : TopologicalSpace Perm3 := ⊥

/-- `Perm3` is discrete. -/
instance : DiscreteTopology Perm3 := ⟨rfl⟩

/-- The transpositions `σ = (0 1)`, `τ = (1 2)`, which do not commute. -/
abbrev σ₃ : Perm3 := Equiv.swap 0 1

/-- `τ = (1 2)`. -/
abbrev τ₃ : Perm3 := Equiv.swap 1 2

/-- The discrete topology on the cyclic group `Multiplicative (ZMod 2)` of order two. -/
instance : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥

/-- `Multiplicative (ZMod 2)` is discrete. -/
instance : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩

namespace Monoid

/-- Degenerate: `B₀M` is a single point (the classifying space has one vertex), for every `M`. -/
theorem bar_zero_subsingleton (M : Type u) [Monoid M] [TopologicalSpace M] [ContinuousMul M] :
    Subsingleton ((bar M).obj (op ⦋0⦌)) :=
  ⟨fun F G => ComposableArrows.ext₀ (F := F) (G := G) rfl⟩

/-- Characterisation: the inner face of the 2-simplex `(a, b)` of `B_• M` is `ab` (source order).
-/
theorem bar_δ_one_mul (M : Type u) [Monoid M] [TopologicalSpace M] [ContinuousMul M] (a b : M) :
    ComposableArrows.map' (C := SingleObj Mᵐᵒᵖ) (n := 1) (((bar M).δ 1).hom
      (ComposableArrows.mk₂ (X₀ := SingleObj.star Mᵐᵒᵖ) (X₁ := SingleObj.star Mᵐᵒᵖ)
        (X₂ := SingleObj.star Mᵐᵒᵖ) (MulOpposite.op a) (MulOpposite.op b))) 0 1 =
      MulOpposite.op (a * b) :=
  rfl

open Limits in
/-- Characterisation: `BM = |B_• M|` is path-connected for every topological monoid `M` (every
point `|x, u|` is joined inside `Δⁿ` to a vertex, glued to the one point of `B₀M`); for
`M = Perm3` this fails for the discrete six-point space `B₁M`. -/
theorem pathConnectedSpace_classifyingSpace (M : Type u) [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] : PathConnectedSpace (classifyingSpace M) := by
  let F := (SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (bar M)
  let x₀ : (bar M).obj (op ⦋0⦌) := ComposableArrows.mk₀ (SingleObj.star Mᵐᵒᵖ)
  let p₀ : SimplexCategory.toTop.{u}.obj ⦋0⦌ := default
  let b : classifyingSpace M := (coend.ι F ⦋0⦌).hom ((x₀, p₀) : _ × _)
  have h0 : ∀ y, (coend.ι F ⦋0⦌).hom y = b := fun y => by
    have : Subsingleton ((bar M).obj (op ⦋0⦌)) := bar_zero_subsingleton M
    have : Subsingleton ((F.obj (op ⦋0⦌)).obj ⦋0⦌) :=
      inferInstanceAs (Subsingleton ((bar M).obj (op ⦋0⦌) × SimplexCategory.toTop.{u}.obj ⦋0⦌))
    exact congrArg _ (Subsingleton.elim _ _)
  have hn : ∀ (n : SimplexCategory) (y : (F.obj (op n)).obj n),
      Joined ((coend.ι F n).hom y) b := by
    intro n ⟨a, t⟩
    let θ : ⦋0⦌ ⟶ n := SimplexCategory.const ⦋0⦌ n 0
    have hc := congrArg (fun φ => φ.hom ((a, p₀) : _ × _)) (coend.condition F θ)
    simp only [TopCat.hom_comp] at hc
    have hv : (coend.ι F n).hom ((a, SimplexCategory.toTop.map θ p₀) : _ × _) = b :=
      hc.symm.trans (h0 _)
    rw [← hv]
    exact (PathConnectedSpace.joined (X := SimplexCategory.toTop.{u}.obj n) t _).map
      (f := fun s => (coend.ι F n).hom ((a, s) : _ × _))
      ((coend.ι F n).hom.continuous.comp (Continuous.prodMk continuous_const continuous_id))
  have hs : ∀ x : classifyingSpace M, ∃ n y, (coend.ι F n).hom y = x := fun x => by
    obtain ⟨j, y, hy⟩ := Concrete.isColimit_exists_rep _
      (colimit.isColimit (multispanIndexCoend F).multispan) x
    rcases j with f | n
    · refine ⟨_, (((multispanIndexCoend F).multispan).map (WalkingMultispan.Hom.fst f)).hom y,
        Eq.trans ?_ hy⟩
      exact congrArg (fun φ => φ.hom y)
        ((colimit.cocone (multispanIndexCoend F).multispan).w (WalkingMultispan.Hom.fst f))
    · exact ⟨n, y, hy⟩
  refine ⟨⟨b⟩, fun x y => ?_⟩
  obtain ⟨n, x', rfl⟩ := hs x
  obtain ⟨m, y', rfl⟩ := hs y
  exact (hn n x').trans (hn m y').symm

/-- Characterisation: the closing face of `B^cyc_• M` is `d₁(m₀; m₁) = (m₁m₀)`. -/
theorem cyclicBar_δ_one_snd (M : Type u) [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    (m₀ m₁ : M) :
    (((cyclicBar M).δ (n := 0) 1).hom
      ((ComposableArrows.mk₁ (X₀ := SingleObj.star Mᵐᵒᵖ) (X₁ := SingleObj.star Mᵐᵒᵖ)
        (MulOpposite.op m₁), MulOpposite.op m₀) : BarSimplex M 1 × Mᵐᵒᵖ)).2 =
      MulOpposite.op (m₁ * m₀) := by
  have e : (SimplexCategory.δ (n := 0) 1).toOrderHom = ⟨fun _ => 0, monotone_const⟩ := by
    ext i; fin_cases i; rfl
  change (CyclicBarSimplex.map (SimplexCategory.δ (n := 0) 1).toOrderHom _).2 = _
  rw [e]
  simp only [CyclicBarSimplex.map, Nat.reduceAdd, Fin.isValue, OrderHom.coe_mk, Fin.reduceLast,
    homOfLE_leOfHom, ComposableArrows.mk₁_map, ComposableArrows.Mk₁.map, homOfLE_refl,
    Fin.zero_eta, ComposableArrows.Mk₁.obj, SingleObj.comp_as_mul, MulOpposite.op_mul]
  exact congrArg (· * MulOpposite.op m₁) (one_mul (MulOpposite.op m₀))

/-- Characterisation: `t₂(m₀; m₁, m₂) = (m₂; m₀, m₁)`, fixing the direction of the rotation (at
`n = 1` both directions are the swap). -/
theorem cyclicOperator_two (M : Type u) [Monoid M] (m₀ m₁ m₂ : M) :
    let x : CyclicBarSimplex M 2 :=
      (ComposableArrows.mk₂ (X₀ := SingleObj.star Mᵐᵒᵖ) (X₁ := SingleObj.star Mᵐᵒᵖ)
        (X₂ := SingleObj.star Mᵐᵒᵖ) (MulOpposite.op m₁) (MulOpposite.op m₂), MulOpposite.op m₀)
    (cyclicOperator M x).2 = MulOpposite.op m₂ ∧
      ((cyclicOperator M x).1.map' 0 1 : Mᵐᵒᵖ) = MulOpposite.op m₀ ∧
      ((cyclicOperator M x).1.map' 1 2 : Mᵐᵒᵖ) = MulOpposite.op m₁ :=
  ⟨rfl, rfl, rfl⟩

/-- Characterisation: `t₁(m₀; m₁) = (m₁; m₀)`, the closing arrow of `t₁x` is the last arrow `m₁`
of `x` (rotation towards the front, Loday's convention). -/
theorem cyclicOperator_one_snd (M : Type u) [Monoid M]
    (F : ComposableArrows (SingleObj Mᵐᵒᵖ) 1) (m₀ : Mᵐᵒᵖ) :
    (cyclicOperator M ((F, m₀) : CyclicBarSimplex M 1)).2 = (F.map' 0 1 : Mᵐᵒᵖ) :=
  rfl

/-- Characterisation: the chain of `t₁(m₀; m₁)` is `m₀` (the old closing arrow moves to the front).
-/
theorem cyclicOperator_one_fst (M : Type u) [Monoid M]
    (F : ComposableArrows (SingleObj Mᵐᵒᵖ) 1) (m₀ : Mᵐᵒᵖ) :
    ((cyclicOperator M ((F, m₀) : CyclicBarSimplex M 1)).1.map' 0 1 : Mᵐᵒᵖ) = m₀ :=
  rfl

open Limits in
/-- Degenerate: every point of `B^cyc M = |B^cyc_• M|` is joined by a path to the image of a
`0`-simplex `(m₀) ∈ B^cyc_0 M = M` (a point `|x, u|` is joined inside `Δⁿ` to a vertex). -/
theorem cyclicBarSpace_joined_zeroSimplex (M : Type u) [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] (x : cyclicBarSpace M) : ∃ y : (cyclicBar M).obj (op ⦋0⦌),
      Joined x ((coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
        (cyclicBar M)) ⦋0⦌).hom ((y, default) : _ × SimplexCategory.toTop.{u}.obj ⦋0⦌)) := by
  let F := (SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (cyclicBar M)
  let p₀ : SimplexCategory.toTop.{u}.obj ⦋0⦌ := default
  have hn : ∀ (n : SimplexCategory) (y : (F.obj (op n)).obj n), ∃ z : (cyclicBar M).obj (op ⦋0⦌),
      Joined ((coend.ι F n).hom y) ((coend.ι F ⦋0⦌).hom ((z, p₀) : _ × _)) := by
    intro n ⟨a, t⟩
    let θ : ⦋0⦌ ⟶ n := SimplexCategory.const ⦋0⦌ n 0
    have hc := congrArg (fun φ => φ.hom ((a, p₀) : _ × _)) (coend.condition F θ)
    simp only [TopCat.hom_comp] at hc
    refine ⟨((cyclicBar M).map θ.op).hom a, ?_⟩
    have hv : (coend.ι F n).hom ((a, SimplexCategory.toTop.map θ p₀) : _ × _) =
        (coend.ι F ⦋0⦌).hom ((((cyclicBar M).map θ.op).hom a, p₀) : _ × _) := hc.symm
    rw [← hv]
    exact (PathConnectedSpace.joined (X := SimplexCategory.toTop.{u}.obj n) t _).map
      (f := fun s => (coend.ι F n).hom ((a, s) : _ × _))
      ((coend.ι F n).hom.continuous.comp (Continuous.prodMk continuous_const continuous_id))
  obtain ⟨j, y, hy⟩ := Concrete.isColimit_exists_rep _
    (colimit.isColimit (multispanIndexCoend F).multispan) x
  rcases j with f | n
  · obtain ⟨z, hz⟩ := hn _ ((((multispanIndexCoend F).multispan).map
      (WalkingMultispan.Hom.fst f)).hom y)
    refine ⟨z, ?_⟩
    rw [← hy]
    refine Eq.ndrec (motive := fun w => Joined w _) hz ?_
    exact congrArg (fun φ => φ.hom y)
      ((colimit.cocone (multispanIndexCoend F).multispan).w (WalkingMultispan.Hom.fst f))
  · exact hn n y |>.imp fun _ h => hy ▸ h

/-- The total product `m₁ ⋯ mₙ m₀ ∈ M` of a simplex `(m₀; m₁, …, mₙ)` of `B^cyc_n M`. -/
def cyclicBarTotal {M : Type u} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M] {n : ℕ}
    (x : BarSimplex M n × Mᵐᵒᵖ) : M :=
  MulOpposite.unop (α := M) (x.1.map (homOfLE (Fin.zero_le (Fin.last n)))) * x.2.unop

/-- For commutative `M` the total product is invariant under every simplicial operator. -/
theorem cyclicBarTotal_map {M : Type u} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    {k n : ℕ} (θ : Fin (k + 1) →o Fin (n + 1)) (x : BarSimplex M n × Mᵐᵒᵖ) :
    cyclicBarTotal (CyclicBarSimplex.map (M := M) θ x) = cyclicBarTotal x := by
  obtain ⟨F, m₀⟩ := x
  have key : F.map (homOfLE (Fin.zero_le (Fin.last n))) =
      F.map (homOfLE (Fin.zero_le (θ 0))) ≫ F.map (homOfLE (θ.monotone (Fin.zero_le (Fin.last k))))
        ≫ F.map (homOfLE (Fin.le_last (θ (Fin.last k)))) := by
    rw [← F.map_comp, ← F.map_comp]; rfl
  change MulOpposite.unop (α := M) (F.map (homOfLE (θ.monotone (Fin.zero_le (Fin.last k))))) *
      MulOpposite.unop (α := M) (F.map (homOfLE (Fin.le_last (θ (Fin.last k)))) ≫
        (m₀ : F.obj (Fin.last n) ⟶ F.obj 0) ≫ F.map (homOfLE (Fin.zero_le (θ 0)))) =
    MulOpposite.unop (α := M) (F.map (homOfLE (Fin.zero_le (Fin.last n)))) * m₀.unop
  rw [key]
  simp only [SingleObj.comp_as_mul]
  erw [MulOpposite.unop_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, MulOpposite.unop_mul]
  ac_rfl

open Limits in
/-- Non-degenerate: for a commutative topological monoid `M` the total product descends through
the coend to a continuous surjection `B^cyc M → M` (`(m₀) ↦ m₀` on `0`-simplices). -/
theorem exists_surjective_cyclicBarSpace (M : Type u) [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] :
    ∃ f : C(cyclicBarSpace M, M), Function.Surjective f := by
  let F := (SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (cyclicBar M)
  have hc (n : ℕ) : Continuous fun x : BarSimplex M n × Mᵐᵒᵖ => cyclicBarTotal x :=
    Continuous.congr ((MulOpposite.continuous_unop.comp ((continuous_apply
      (⟨(0, Fin.last n), Fin.zero_le _⟩ : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2})).comp
        ((continuous_induced_dom (f := fun F : BarSimplex M n => chainComposites M F)).comp
          continuous_fst))).mul (MulOpposite.continuous_unop.comp continuous_snd)) fun _ => rfl
  let f (j : SimplexCategory) : (F.obj (op j)).obj j ⟶ TopCat.of M :=
    TopCat.ofHom ⟨fun p => cyclicBarTotal (M := M) (n := j.len) p.1,
      (hc j.len).comp continuous_fst⟩
  let d : cyclicBarSpace M ⟶ TopCat.of M := coend.desc f (fun i j g => TopCat.ext fun p =>
    cyclicBarTotal_map (M := M) g.toOrderHom p.1)
  refine ⟨d.hom, fun m => ⟨(coend.ι F ⦋0⦌).hom
    (((ComposableArrows.mk₀ (SingleObj.star Mᵐᵒᵖ), MulOpposite.op m) :
      BarSimplex M 0 × Mᵐᵒᵖ), (default : SimplexCategory.toTop.{u}.obj ⦋0⦌)), ?_⟩⟩
  have h := congrArg (fun φ => φ.hom (((ComposableArrows.mk₀ (SingleObj.star Mᵐᵒᵖ),
      MulOpposite.op m) : BarSimplex M 0 × Mᵐᵒᵖ), (default : SimplexCategory.toTop.{u}.obj ⦋0⦌)))
    (coend.ι_desc f (fun i j g => TopCat.ext fun p =>
      cyclicBarTotal_map (M := M) g.toOrderHom p.1) ⦋0⦌)
  refine h.trans ?_
  change MulOpposite.unop (α := M) ((ComposableArrows.mk₀ (SingleObj.star Mᵐᵒᵖ)).map (𝟙 _)) * m =
    m
  rw [CategoryTheory.Functor.map_id, SingleObj.id_as_one, MulOpposite.unop_one, one_mul]

/-- Non-degenerate: `B^cyc C₂` is not path-connected (it surjects continuously onto the discrete
two-point `C₂`), unlike `BC₂` (`pathConnectedSpace_classifyingSpace`). -/
theorem not_pathConnectedSpace_cyclicBarSpace :
    ¬ PathConnectedSpace (cyclicBarSpace (Multiplicative (ZMod 2))) := by
  intro _
  obtain ⟨f, hf⟩ := exists_surjective_cyclicBarSpace (Multiplicative (ZMod 2))
  have h := (isPreconnected_univ.image f f.continuous.continuousOn)
  rw [Set.image_univ_of_surjective hf] at h
  exact absurd (h.subsingleton (Set.mem_univ (Multiplicative.ofAdd 0))
    (Set.mem_univ (Multiplicative.ofAdd 1)))
    (by decide)

/-- In a chain of `SingleObj Mᵐᵒᵖ` the composite over `a ≤ b` depends on `a`, `b` only.
-/
theorem chain_map_congr {M : Type u} [Monoid M] {n : ℕ} (F : ComposableArrows (SingleObj Mᵐᵒᵖ) n)
    {a b a' b' : Fin (n + 1)} (h : a ≤ b) (h' : a' ≤ b') (ha : a = a') (hb : b = b') :
    MulOpposite.unop (α := M) (F.map (homOfLE h)) =
      MulOpposite.unop (α := M) (F.map (homOfLE h')) := by
  subst ha hb; rfl

/-- In a chain of `SingleObj Mᵐᵒᵖ` the composite over `a ≤ a` is `1`. -/
theorem chain_map_self {M : Type u} [Monoid M] {n : ℕ} (F : ComposableArrows (SingleObj Mᵐᵒᵖ) n)
    {a b : Fin (n + 1)} (h : a ≤ b) (hab : a = b) :
    MulOpposite.unop (α := M) (F.map (homOfLE h)) = 1 := by
  subst hab
  exact congrArg MulOpposite.unop ((congrArg F.map (homOfLE_refl (le_refl a))).trans (F.map_id a))

/-- The composites of a chain of `SingleObj Mᵐᵒᵖ` depend continuously on a parameter
when its consecutive arrows do. -/
theorem continuous_chain_map {M : Type u} [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    {X : Type*} [TopologicalSpace X] {n : ℕ} (G : X → ComposableArrows (SingleObj Mᵐᵒᵖ) n)
    (hG : ∀ i : Fin n,
      Continuous fun x => MulOpposite.unop (α := M) ((G x).map (homOfLE i.castSucc_lt_succ.le)))
    (a b : Fin (n + 1)) (h : a ≤ b) :
    Continuous fun x => MulOpposite.unop (α := M) ((G x).map (homOfLE h)) := by
  induction b using Fin.induction with
  | zero =>
    exact continuous_const.congr fun x =>
      (chain_map_self (G x) h (le_antisymm h (Fin.zero_le _))).symm
  | succ b ih =>
    rcases eq_or_lt_of_le h with hab | hab
    · exact continuous_const.congr fun x => (chain_map_self (G x) h hab).symm
    · have h' : a ≤ b.castSucc := Fin.le_castSucc_iff.2 hab
      refine ((ih h').mul (hG b)).congr fun x => ?_
      show _ = MulOpposite.unop (α := M)
        ((G x).map (homOfLE h' ≫ homOfLE b.castSucc_lt_succ.le))
      rw [Functor.map_comp, SingleObj.comp_as_mul, MulOpposite.unop_mul, Pi.mul_apply]

/-- `(finRotate (n + 1))⁻¹ 0 = n`. -/
theorem finRotate_symm_zero (n : ℕ) : (finRotate (n + 1)).symm 0 = Fin.last n := by
  rw [Equiv.symm_apply_eq, finRotate_last]

/-- `(finRotate (n + 2))⁻¹ 1 = 0`. -/
theorem finRotate_symm_one (n : ℕ) : (finRotate (n + 2)).symm 1 = 0 := by
  rw [Equiv.symm_apply_eq, finRotate_apply, zero_add]

/-- `(finRotate (n + 2))⁻¹ (k + 2) = k + 1`. -/
theorem finRotate_symm_succ_succ {n : ℕ} (k : Fin n) :
    (finRotate (n + 2)).symm k.succ.succ = k.castSucc.succ := by
  rw [Equiv.symm_apply_eq, finRotate_apply, Fin.succ_castSucc, Fin.coeSucc_eq_succ]

/-- `CyclicBarSimplex M n ≃ Mⁿ⁺¹`, `(F, m₀) ↦ (m₀, m₁, …, mₙ)`: the closing arrow
first, then the `n` consecutive arrows of the chain `F`. -/
def cyclicBarSimplexEquiv (M : Type u) [Monoid M] (n : ℕ) :
    CyclicBarSimplex M n ≃ (Fin (n + 1) → M) where
  toFun x := Fin.cons (MulOpposite.unop x.2) fun i =>
    MulOpposite.unop (α := M) (x.1.map (homOfLE i.castSucc_lt_succ.le))
  invFun v := (ComposableArrows.mkOfObjOfMapSucc (fun _ => SingleObj.star Mᵐᵒᵖ)
    fun i => (MulOpposite.op (v i.succ) : Mᵐᵒᵖ), MulOpposite.op (v 0))
  left_inv x := by
    obtain ⟨F, m₀⟩ := x
    refine Prod.ext ?_ (by simp only [Fin.cons_zero, MulOpposite.op_unop])
    refine ComposableArrows.ext (fun _ => rfl) fun i hi => ?_
    rw [ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i hi]
    simp only [Fin.cons_succ, MulOpposite.op_unop, eqToHom_refl, Category.id_comp,
      Category.comp_id]
  right_inv v := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero, MulOpposite.unop_op]
    · simp only [Fin.cons_succ]
      have h := ComposableArrows.mkOfObjOfMapSucc_map_succ (fun _ => SingleObj.star Mᵐᵒᵖ)
        (fun i => (MulOpposite.op (v i.succ) : Mᵐᵒᵖ)) i.1 i.2
      exact congrArg MulOpposite.unop h

/-- The `0`-th coordinate of `cyclicBarSimplexEquiv` is the closing arrow `m₀`. -/
theorem cyclicBarSimplexEquiv_zero (M : Type u) [Monoid M] {n : ℕ} (x : CyclicBarSimplex M n) :
    cyclicBarSimplexEquiv M n x 0 = MulOpposite.unop x.2 := rfl

/-- The `(i + 1)`-st coordinate of `cyclicBarSimplexEquiv` is the arrow `i → i + 1`. -/
theorem cyclicBarSimplexEquiv_succ (M : Type u) [Monoid M] {n : ℕ} (x : CyclicBarSimplex M n)
    (i : Fin n) : cyclicBarSimplexEquiv M n x i.succ =
      MulOpposite.unop (α := M) (x.1.map (homOfLE i.castSucc_lt_succ.le)) := rfl

/-- `cyclicBarSimplexEquiv` is a homeomorphism `B^cyc_n M ≅ Mⁿ⁺¹` for the topology of
`cyclicBar` (all composites of the chain, and `m₀`). -/
def cyclicBarSimplexHomeomorph (M : Type u) [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    (n : ℕ) : (cyclicBar M).obj (op ⦋n⦌) ≃ₜ (Fin (n + 1) → M) where
  toEquiv := cyclicBarSimplexEquiv M n
  continuous_toFun := continuous_pi fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact MulOpposite.continuous_unop.comp continuous_snd
    · exact MulOpposite.continuous_unop.comp ((continuous_apply
        (⟨(i.castSucc, i.succ), i.castSucc_lt_succ.le⟩ :
          {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2})).comp
        ((continuous_induced_dom (f := fun F : BarSimplex M n => chainComposites M F)).comp
          continuous_fst))
  continuous_invFun := by
    change Continuous fun v : Fin (n + 1) → M => Prod.mk (α := BarSimplex M n)
      (ComposableArrows.mkOfObjOfMapSucc (fun _ => SingleObj.star Mᵐᵒᵖ)
        fun i => (MulOpposite.op (v i.succ) : Mᵐᵒᵖ)) (MulOpposite.op (v 0))
    refine Continuous.prodMk (continuous_induced_rng.2 (continuous_pi fun p => ?_))
      (MulOpposite.continuous_op.comp (continuous_apply 0))
    refine MulOpposite.continuous_op.comp (continuous_chain_map (M := M)
      (fun v : Fin (n + 1) → M => ComposableArrows.mkOfObjOfMapSucc
        (fun _ => SingleObj.star Mᵐᵒᵖ) fun i => (MulOpposite.op (v i.succ) : Mᵐᵒᵖ))
      (fun i => (continuous_apply i.succ).congr fun v => ?_) p.1.1 p.1.2 p.2)
    exact (congrArg MulOpposite.unop
      (ComposableArrows.mkOfObjOfMapSucc_map_succ (fun _ => SingleObj.star Mᵐᵒᵖ)
        (fun i => (MulOpposite.op (v i.succ) : Mᵐᵒᵖ)) i.1 i.2)).symm

/-- Characterisation (direction of `t_n`, every `n`): in coordinates `t_n(m₀, …, mₙ) =
(mₙ, m₀, …, mₙ₋₁)`, i.e. `t_n` is precomposition with `(finRotate (n + 1))⁻¹`. -/
theorem cyclicBarSimplexEquiv_cyclicOperator (M : Type u) [Monoid M] (n : ℕ)
    (x : CyclicBarSimplex M n) :
    cyclicBarSimplexEquiv M n (cyclicOperator M x) =
      cyclicBarSimplexEquiv M n x ∘ (finRotate (n + 1)).symm := by
  cases n with
  | zero => funext j; exact congrArg _ (Subsingleton.elim (α := Fin 1) _ _)
  | succ n =>
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · have : (finRotate (n + 2)).symm 0 = Fin.last (n + 1) := by
      rw [Equiv.symm_apply_eq, finRotate_last]
    rw [Function.comp_apply, this, ← Fin.succ_last, cyclicBarSimplexEquiv_succ,
      cyclicBarSimplexEquiv_zero]
    show MulOpposite.unop (α := M) (x.1.map' n (n + 1)) = _
    exact congrArg MulOpposite.unop (congrArg x.1.map (Subsingleton.elim _ _))
  · refine Fin.cases ?_ (fun k => ?_) i
    · have : (finRotate (n + 2)).symm (Fin.succ 0) = 0 := by
        rw [Equiv.symm_apply_eq, finRotate_apply]; rfl
      rw [Function.comp_apply, this, cyclicBarSimplexEquiv_succ, cyclicBarSimplexEquiv_zero]
      rfl
    · have : (finRotate (n + 2)).symm k.succ.succ = k.castSucc.succ := by
        rw [Equiv.symm_apply_eq, finRotate_apply, Fin.succ_castSucc, Fin.coeSucc_eq_succ]
      rw [Function.comp_apply, this, cyclicBarSimplexEquiv_succ, cyclicBarSimplexEquiv_succ]
      show MulOpposite.unop (α := M) (x.1.map (homOfLE _)) = _
      exact congrArg MulOpposite.unop (congrArg x.1.map (Subsingleton.elim _ _))

/-- Characterisation (Connes): `t_n^{n+1} = id` on `B^cyc_n M`, for every `n` (at the edge
`n = 0`, `t₀ = id`). -/
theorem cyclicOperator_iterate (M : Type u) [Monoid M] (n : ℕ) (x : CyclicBarSimplex M n) :
    (cyclicOperator M)^[n + 1] x = x := by
  have key : ∀ k : ℕ, cyclicBarSimplexEquiv M n ((cyclicOperator M)^[k] x) =
      fun j => cyclicBarSimplexEquiv M n x (j - k • (1 : Fin (n + 1))) := by
    intro k
    induction k with
    | zero => funext j; rw [Function.iterate_zero, id_eq, zero_smul, sub_zero]
    | succ k ih =>
      funext j
      rw [Function.iterate_succ_apply', cyclicBarSimplexEquiv_cyclicOperator, Function.comp_apply,
        ih]
      have : (finRotate (n + 1)).symm j = j - 1 := by
        rw [Equiv.symm_apply_eq, finRotate_apply, sub_add_cancel]
      rw [this, succ_nsmul]
      beta_reduce
      rw [sub_sub, add_comm (1 : Fin (n + 1))]
  apply (cyclicBarSimplexEquiv M n).injective
  have h := card_nsmul_eq_zero (G := Fin (n + 1)) (x := 1)
  rw [Fintype.card_fin] at h
  rw [key, h]
  funext j
  rw [sub_zero]

/-- Characterisation: `d₀(m₀, m₁, …, mₙ₊₁) = (m₀m₁, m₂, …, mₙ₊₁)` in `B^cyc_• M`, every `n`. -/
theorem cyclicBarSimplexEquiv_cyclicBar_δ_zero (M : Type u) [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] (n : ℕ) (x : CyclicBarSimplex M (n + 1)) :
    cyclicBarSimplexEquiv M n (((cyclicBar M).δ (n := n) 0).hom x) =
      Fin.cons (cyclicBarSimplexEquiv M (n + 1) x 0 * cyclicBarSimplexEquiv M (n + 1) x 1)
        fun i => cyclicBarSimplexEquiv M (n + 1) x i.succ.succ := by
  have e : (SimplexCategory.δ (n := n) 0).toOrderHom =
      ⟨Fin.succ, Fin.strictMono_succ.monotone⟩ := by
    ext i
    simp only [SimplexCategory.δ, SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk,
      OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply, Fin.zero_succAbove, Fin.val_succ,
      OrderHom.coe_mk]
  change cyclicBarSimplexEquiv M n
    (CyclicBarSimplex.map (SimplexCategory.δ (n := n) 0).toOrderHom x) = _
  rw [e]
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [Fin.cons_zero, cyclicBarSimplexEquiv_zero]
    show MulOpposite.unop (α := M) (x.1.map (homOfLE _) ≫ x.2 ≫ x.1.map (homOfLE _)) = _
    rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul, MulOpposite.unop_mul, MulOpposite.unop_mul,
      chain_map_self x.1 _ rfl, one_mul]
    exact congrArg (MulOpposite.unop x.2 * ·) (chain_map_congr x.1 _ _ rfl rfl)
  · rw [Fin.cons_succ, cyclicBarSimplexEquiv_succ, cyclicBarSimplexEquiv_succ]
    exact chain_map_congr x.1 _ _ rfl rfl

/-- Characterisation: `dₙ₊₁(m₀, m₁, …, mₙ₊₁) = (mₙ₊₁m₀, m₁, …, mₙ)` in `B^cyc_• M`, every
`n`: the closing face multiplies the last arrow in front of `m₀`. -/
theorem cyclicBarSimplexEquiv_cyclicBar_δ_last (M : Type u) [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] (n : ℕ) (x : CyclicBarSimplex M (n + 1)) :
    cyclicBarSimplexEquiv M n (((cyclicBar M).δ (n := n) (Fin.last (n + 1))).hom x) =
      Fin.cons (cyclicBarSimplexEquiv M (n + 1) x (Fin.last (n + 1)) *
        cyclicBarSimplexEquiv M (n + 1) x 0)
        fun i => cyclicBarSimplexEquiv M (n + 1) x i.castSucc.succ := by
  have e : (SimplexCategory.δ (n := n) (Fin.last (n + 1))).toOrderHom =
      ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩ := by
    ext i
    simp only [SimplexCategory.δ, SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk,
      OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply, Fin.succAbove_last,
      Fin.val_castSucc, OrderHom.coe_mk]
  change cyclicBarSimplexEquiv M n
    (CyclicBarSimplex.map (SimplexCategory.δ (n := n) (Fin.last (n + 1))).toOrderHom x) = _
  rw [e]
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [Fin.cons_zero, cyclicBarSimplexEquiv_zero, ← Fin.succ_last, cyclicBarSimplexEquiv_succ]
    show MulOpposite.unop (α := M) (x.1.map (homOfLE _) ≫ x.2 ≫ x.1.map (homOfLE _)) = _
    rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul, MulOpposite.unop_mul, MulOpposite.unop_mul]
    exact congrArg₂ (· * ·) (chain_map_congr x.1 _ _ rfl rfl)
      ((congrArg (MulOpposite.unop x.2 * ·) (chain_map_self x.1 _ rfl)).trans (mul_one _))
  · rw [Fin.cons_succ, cyclicBarSimplexEquiv_succ, cyclicBarSimplexEquiv_succ]
    exact chain_map_congr x.1 _ _ rfl rfl

/-- Characterisation: an inner face `dₖ` of `B^cyc_• M` (`1 ≤ k ≤ n`, every `n`) multiplies the
consecutive arrows `mₖ mₖ₊₁` in the order of `M` (the order induced by `Mᵐᵒᵖ`). -/
theorem cyclicBarSimplexEquiv_cyclicBar_δ_inner (M : Type u) [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] (n : ℕ) (i : Fin n) (x : CyclicBarSimplex M (n + 1)) :
    cyclicBarSimplexEquiv M n (((cyclicBar M).δ (n := n) i.succ.castSucc).hom x) i.succ =
      cyclicBarSimplexEquiv M (n + 1) x i.castSucc.succ *
        cyclicBarSimplexEquiv M (n + 1) x i.succ.succ := by
  change cyclicBarSimplexEquiv M n
    (CyclicBarSimplex.map (SimplexCategory.δ (n := n) i.succ.castSucc).toOrderHom x) i.succ = _
  have h1 : (SimplexCategory.δ (n := n) i.succ.castSucc).toOrderHom i.castSucc =
      i.castSucc.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 i.castSucc_lt_succ)
  have h2 : (SimplexCategory.δ (n := n) i.succ.castSucc).toOrderHom i.succ = i.succ.succ :=
    Fin.succAbove_of_le_castSucc _ _ le_rfl
  have hab : i.castSucc.castSucc ≤ i.castSucc.succ := i.castSucc.castSucc_lt_succ.le
  have hbc : i.castSucc.succ ≤ i.succ.succ := i.succ.castSucc_lt_succ.le
  rw [cyclicBarSimplexEquiv_succ, cyclicBarSimplexEquiv_succ, cyclicBarSimplexEquiv_succ]
  refine (chain_map_congr x.1 _ (hab.trans hbc) h1 h2).trans ?_
  show MulOpposite.unop (α := M) (x.1.map (homOfLE hab ≫ homOfLE hbc)) = _
  rw [Functor.map_comp, SingleObj.comp_as_mul, MulOpposite.unop_mul]

/-- Characterisation (Connes): `d₀ t_{n+1} = d_{n+1}` on `B^cyc_{n+1} M`, for every `n`. -/
theorem cyclicBar_δ_zero_comp_cyclicOperator (M : Type u) [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] (n : ℕ) (x : CyclicBarSimplex M (n + 1)) :
    ((cyclicBar M).δ (n := n) 0).hom (cyclicOperator M x) =
      ((cyclicBar M).δ (n := n) (Fin.last (n + 1))).hom x := by
  apply (cyclicBarSimplexEquiv M n).injective
  rw [cyclicBarSimplexEquiv_cyclicBar_δ_zero, cyclicBarSimplexEquiv_cyclicBar_δ_last,
    cyclicBarSimplexEquiv_cyclicOperator]
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [Fin.cons_zero, Fin.cons_zero, Function.comp_apply, Function.comp_apply,
      finRotate_symm_zero, finRotate_symm_one]
  · rw [Fin.cons_succ, Fin.cons_succ, Function.comp_apply, finRotate_symm_succ_succ]

/-- Characterisation: `t_n` is continuous on `B^cyc_n M = B_n M × Mᵐᵒᵖ`, for every `n`. -/
theorem continuous_cyclicOperator (M : Type u) [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    (n : ℕ) : Continuous fun x : BarSimplex M n × Mᵐᵒᵖ =>
      (show BarSimplex M n × Mᵐᵒᵖ from cyclicOperator M (n := n) x) := by
  let h := cyclicBarSimplexHomeomorph M n
  refine (h.symm.continuous.comp ((continuous_pi fun j => continuous_apply
    ((finRotate (n + 1)).symm j)).comp h.continuous)).congr fun x => ?_
  apply h.injective
  rw [Function.comp_apply, Function.comp_apply, Homeomorph.apply_symm_apply]
  exact (cyclicBarSimplexEquiv_cyclicOperator M n x).symm

end Monoid

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Characterisation: `S[ΩY] = Σ^∞_+ΩY` collapses the disjoint basepoint (not the constant loop). -/
theorem sphericalGroupRing_collapses_disjoint (A : IndexingSet U) {Y : Type v}
    [TopologicalSpace Y] [PathConnectedSpace Y] (y₀ : Y)
    (E : SphericalGroupRing.{u, v, w} A y₀) (V : A) (x : OnePoint ↥V.1) :
    E.unit.map V (x, Sum.inr ()) = E.spectrum.obj.base V :=
  E.unit.map_base V x

/-- Test (degenerate): `S[Ω*] ≃ Σ^∞S⁰ = 𝕊`: for `Y = *`, every `S[ΩY]` is isomorphic to every
suspension spectrum of `(Bool, true) = S⁰` (the two universal properties, along
`Path () () ⊔ * ≃ Bool` sending the disjoint point to `true`). -/
theorem sphericalGroupRing_point (A : IndexingSet U) (E : SphericalGroupRing.{u, 0, w} A ())
    (S : SuspensionSpectrum.{u, 0, w} A true) : Nonempty (E.spectrum ≅ S.spectrum) := by
  let e : C(Path (() : Unit) () ⊕ Unit, Bool) :=
    ⟨Sum.elim (fun _ => false) (fun _ => true),
      continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩⟩
  let e' : C(Bool, Path (() : Unit) () ⊕ Unit) :=
    ⟨fun b => bif b then .inr () else .inl (Path.refl ()), continuous_of_discreteTopology⟩
  have hee' : ∀ x, e' (e x) = x := by
    rintro (p | ⟨⟩)
    · exact congrArg Sum.inl (Path.ext (funext fun _ => rfl))
    · rfl
  have he'e : ∀ b, e (e' b) = b := by rintro (_ | _) <;> rfl
  let tr : ∀ {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {x₀ : X} {x₀' : X'}
      {Y : Prespectrum.{u, w} A} (φ : C(X', X)), φ x₀' = x₀ → SuspensionHom x₀ Y →
        SuspensionHom x₀' Y := fun φ hφ g =>
    { map := fun V => (g.map V).comp ((ContinuousMap.id _).prodMap φ)
      map_infty := fun V x => g.map_infty V (φ x)
      map_base := fun V v => by
        change g.map V (v, φ _) = _
        rw [hφ]
        exact g.map_base V v
      map_structureMap := fun V W h v a x => g.map_structureMap V W h v a (φ x) }
  obtain ⟨f, hf, -⟩ := E.universal S.spectrum (tr e rfl S.unit)
  obtain ⟨g, hg, -⟩ := S.universal E.spectrum (tr e' rfl E.unit)
  obtain ⟨_, -, hE⟩ := E.universal E.spectrum E.unit
  obtain ⟨_, -, hS⟩ := S.universal S.spectrum S.unit
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · refine (hE _ fun V => ?_).trans (hE _ fun V => rfl).symm
    ext ⟨v, x⟩
    have h1 := congrArg (fun φ => φ (v, x)) (hf V)
    have h2 := congrArg (fun φ => φ (v, e x)) (hg V)
    simp only [ContinuousMap.comp_apply] at h1 h2 ⊢
    change g.hom.map V (f.hom.map V _) = _
    rw [h1]
    exact h2.trans (congrArg (fun y => E.unit.map V (v, y)) (hee' x))
  · refine (hS _ fun V => ?_).trans (hS _ fun V => rfl).symm
    ext ⟨v, x⟩
    have h1 := congrArg (fun φ => φ (v, x)) (hg V)
    have h2 := congrArg (fun φ => φ (v, e' x)) (hf V)
    simp only [ContinuousMap.comp_apply] at h1 h2 ⊢
    change f.hom.map V (g.hom.map V _) = _
    rw [h1]
    exact h2.trans (congrArg (fun y => S.unit.map V (v, y)) (he'e x))

end CoordinateFree

namespace SimplexCategory

/-- `sd₂[0] = [1]` (two copies of a point). -/
theorem edgewiseSubdivision_two_obj_zero : (edgewiseSubdivision 2).obj ⦋0⦌ = ⦋1⦌ := rfl

/-- Degenerate: `sd₁` is the identity on objects. -/
theorem edgewiseSubdivision_one_obj (n : SimplexCategory) : (edgewiseSubdivision 1).obj n = n :=
  SimplexCategory.ext (by
    simp only [edgewiseSubdivision, mkHom, mul_one, add_tsub_cancel_right, mk_len])

/-- Characterisation: `sd₂(δ⁰ : [0] → [1])` sends the second copy's vertex to `3` (concatenation
`[1] ⊔ [1]`, not interleaving). -/
theorem edgewiseSubdivision_two_δ :
    ((edgewiseSubdivision 2).map (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌)).toOrderHom 1 = 3 := by
  decide +kernel

end SimplexCategory

namespace CategoryTheory.MonObj

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C] {A : C} [MonObj A]

/-- Characterisation: `t₀ = id` in every cyclic bar construction (`A^{⊗1}` has no rotation). -/
theorem CyclicBar.t_zero (B : CyclicBar A) : B.t 0 = 𝟙 _ := by
  have hr : tensorPowRotate A 0 = 𝟙 _ := by
    change (β_ A (𝟙_ C)).hom ≫ (λ_ A).hom ≫ (ρ_ A).inv = 𝟙 _
    rw [← Category.assoc, braiding_leftUnitor, Iso.hom_inv_id]
  have h := B.t_rotate 0
  rw [hr, Category.comp_id] at h
  exact (cancel_mono (B.iso 0).hom).1 (h.trans (Category.id_comp _).symm)

/-- Characterisation: `d₁ t₁ = d₀` on `A ⊗ A`, i.e. `d₁(a₀ ⊗ a₁) = a₁a₀`. -/
theorem CyclicBar.t_one_δ_one (B : CyclicBar A) :
    B.t 1 ≫ B.obj.δ (n := 0) 1 = B.obj.δ (n := 0) 0 := by
  have h := B.t_δ 0 0
  rw [B.t_zero, Category.comp_id] at h
  exact h

/-- Characterisation: the boundary `C₁ → C₀` of `HH(A)` is `d₀ − d₁` of the diagonal of the
cyclic bar construction. -/
theorem hochschildHomology_d_one_zero {A : ModuleCat.{0} ℤ} [MonObj A]
    {P : SimplexCategoryᵒᵖ ⥤ ModuleCat.{0} ℤ} [MonObj P]
    (r : FlatSimplicialResolution A P) (B : CyclicBar P) :
    (hochschildHomology r B).d 1 0 =
      (B.obj.δ 0).app (op ⦋1⦌) ≫ (B.obj.obj (op ⦋0⦌)).map (SimplexCategory.δ 0).op -
        (B.obj.δ 1).app (op ⦋1⦌) ≫ (B.obj.obj (op ⦋0⦌)).map (SimplexCategory.δ 1).op := by
  simp only [hochschildHomology, AlgebraicTopology.alternatingFaceMapComplex_obj_X,
    Functor.comp_obj, Functor.diag_obj, Functor.uncurry_obj_obj,
    AlgebraicTopology.alternatingFaceMapComplex_obj_d,
    AlgebraicTopology.AlternatingFaceMapComplex.objD, Nat.reduceAdd, Int.reduceNeg,
    SimplicialObject.δ, Functor.comp_map, Functor.diag_map, Functor.uncurry_obj_map,
    Fin.sum_univ_two, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_smul,
    Nat.mod_succ, pow_one, neg_smul, sub_eq_add_neg]

/-- Non-instance: a resolution of `ℤ` has a unital augmentation, so `ε ≠ 0`. -/
theorem FlatSimplicialResolution.ε_ne_zero {P : SimplexCategoryᵒᵖ ⥤ ModuleCat.{0} ℤ} [MonObj P]
    (r : FlatSimplicialResolution (𝟙_ (ModuleCat.{0} ℤ)) P) : r.ε ≠ 0 := by
  intro h
  have h1 := r.ε_one (op ⦋0⦌)
  rw [h, NatTrans.app_zero, Limits.comp_zero] at h1
  have h2 := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℤ) ⟶ 𝟙_ (ModuleCat.{0} ℤ) => f.hom (1 : ℤ)) h1
  exact (by decide : (0 : ℤ) ≠ 1) h2

/-- Agreement (flat case): `ℤ` is its own flat simplicial resolution (constant, `ε = id`). -/
def unitResolution :
    FlatSimplicialResolution (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (SimplexCategoryᵒᵖ ⥤ ModuleCat.{0} ℤ)) where
  ε := 𝟙 _
  ε_one _ := rfl
  ε_mul _ := by
    simp only [Monoidal.tensorObj_obj, Monoidal.tensorUnit_obj, Functor.const_obj_obj, mul_def,
      Monoidal.leftUnitor_hom_app, NatTrans.id_app, Category.comp_id, tensorHom_id,
      whiskerRight_id, Category.id_comp, Iso.hom_inv_id]
  flat _ := inferInstanceAs (Module.Flat ℤ ℤ)
  quasiIso := by rw [CategoryTheory.Functor.map_id]; infer_instance

variable (C) in
/-- `𝟙 ≅ 𝟙^{⊗ k} = 𝟙 ⊗ (𝟙 ⊗ ⋯ ⊗ 𝟙)`, by left unitors. -/
def unitPow (k : ℕ) : 𝟙_ C ≅ tensorPow (𝟙_ C) k :=
  match k with
  | 0 => Iso.refl _
  | k + 1 => (λ_ (𝟙_ C)).symm ≪≫ whiskerLeftIso (𝟙_ C) (unitPow k)

omit [SymmetricCategory C] in
/-- `unitPow` is compatible with `A^{⊗ k} ⊗ A ≅ A^{⊗ (k+1)}` at `A = 𝟙`. -/
theorem unitPow_append (k : ℕ) :
    (unitPow C k).hom ▷ 𝟙_ C ≫ (tensorPowAppend (𝟙_ C) k).hom =
      (λ_ (𝟙_ C)).hom ≫ (unitPow C (k + 1)).hom := by
  induction k with
  | zero =>
    change 𝟙 _ ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv =
      (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ 𝟙 _
    rw [unitors_inv_equal]
    simp only [whiskerRight_id, Category.id_comp, Iso.hom_inv_id, whiskerLeft_id,
      Category.comp_id]
  | succ k ih =>
    change ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (unitPow C k).hom) ▷ 𝟙_ C ≫
        (α_ (𝟙_ C) (tensorPow (𝟙_ C) k) (𝟙_ C)).hom ≫ 𝟙_ C ◁ (tensorPowAppend (𝟙_ C) k).hom =
      (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (unitPow C (k + 1)).hom
    have : ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (unitPow C k).hom) ▷ 𝟙_ C ≫
        (α_ (𝟙_ C) (tensorPow (𝟙_ C) k) (𝟙_ C)).hom ≫ 𝟙_ C ◁ (tensorPowAppend (𝟙_ C) k).hom =
        (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫
          𝟙_ C ◁ ((unitPow C k).hom ▷ 𝟙_ C ≫ (tensorPowAppend (𝟙_ C) k).hom) := by
      monoidal
    rw [this, ih]
    monoidal

omit [SymmetricCategory C] in
/-- `unitPow` is compatible with the multiplication of the first two factors. -/
theorem unitPow_δ (n : ℕ) :
    (unitPow C (n + 1 + 1)).hom ≫ (α_ (𝟙_ C) (𝟙_ C) (tensorPow (𝟙_ C) n)).inv ≫
      μ[𝟙_ C] ▷ tensorPow (𝟙_ C) n = (unitPow C (n + 1)).hom := by
  change ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (unitPow C n).hom)) ≫
    (α_ (𝟙_ C) (𝟙_ C) (tensorPow (𝟙_ C) n)).inv ≫ (λ_ (𝟙_ C)).hom ▷ tensorPow (𝟙_ C) n =
      (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (unitPow C n).hom
  monoidal

omit [SymmetricCategory C] in
/-- `unitPow` is compatible with inserting the unit after the first factor. -/
theorem unitPow_σ (n : ℕ) :
    (unitPow C (n + 1)).hom ≫ 𝟙_ C ◁ ((λ_ (tensorPow (𝟙_ C) n)).inv ≫ η[𝟙_ C] ▷ _) =
      (unitPow C (n + 1 + 1)).hom := by
  change ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (unitPow C n).hom) ≫
    𝟙_ C ◁ ((λ_ (tensorPow (𝟙_ C) n)).inv ≫ 𝟙 (𝟙_ C) ▷ _) =
      (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (unitPow C n).hom)
  monoidal

/-- `unitPow` is fixed by the rotation of `𝟙^{⊗ (n+1)}`. -/
theorem unitPow_rotate (n : ℕ) :
    (unitPow C (n + 1)).hom ≫ tensorPowRotate (𝟙_ C) n = (unitPow C (n + 1)).hom := by
  change ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (unitPow C n).hom) ≫
    (β_ (𝟙_ C) (tensorPow (𝟙_ C) n)).hom ≫ (tensorPowAppend (𝟙_ C) n).hom = _
  rw [Category.assoc, BraidedCategory.braiding_naturality_right_assoc,
    unitPow_append, braiding_leftUnitor_assoc, ← unitors_equal, Iso.inv_hom_id_assoc]

variable (C) in
/-- The cyclic bar construction of the unit `𝟙` of a symmetric monoidal category: the
constant simplicial object `𝟙`, `t = id`, `𝟙 ≅ 𝟙^{⊗(n+1)}` by unitors. -/
def unitCyclicBar : CyclicBar (𝟙_ C) where
  obj := (Functor.const _).obj (𝟙_ C)
  t _ := 𝟙 _
  iso n := unitPow C (n + 1)
  δ_zero n := by
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _)))
    rw [unitPow_δ]
    exact (Iso.hom_inv_id _).symm
  σ_zero n := by
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [unitPow_σ]
    exact (Iso.hom_inv_id _).symm
  t_rotate n := (Category.id_comp _).trans (unitPow_rotate n)
  t_δ _ _ := rfl
  t_σ _ _ := rfl

/-- `HH(ℤ)` on the constant resolution and the cyclic bar of the unit is the alternating
constant complex `ℤ ←0- ℤ ←𝟙- ℤ ←0- ⋯` (Mathlib's `alternatingFaceMapComplexConst`). -/
def hochschildHomologyUnitIso : hochschildHomology unitResolution
    (unitCyclicBar (SimplexCategoryᵒᵖ ⥤ ModuleCat.{0} ℤ)) ≅
      ChainComplex.alternatingConst.obj (𝟙_ (ModuleCat.{0} ℤ)) :=
  (AlgebraicTopology.alternatingFaceMapComplex _).mapIso
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])) ≪≫
    AlgebraicTopology.alternatingFaceMapComplexConst.app _

/-- Test (`HH_0(A) = A/[A, A]` at `A = ℤ`): `HH_0(ℤ) ≅ ℤ`, on the constant resolution of `ℤ`
and the cyclic bar of the unit. -/
theorem hochschildHomology_unitCyclicBar_homology_zero :
    Nonempty ((hochschildHomology unitResolution
      (unitCyclicBar (SimplexCategoryᵒᵖ ⥤ ModuleCat.{0} ℤ))).homology 0 ≅ 𝟙_ (ModuleCat.{0} ℤ)) :=
  ⟨(HomologicalComplex.homologyFunctor _ _ 0).mapIso hochschildHomologyUnitIso ≪≫
    ChainComplex.alternatingConstHomologyZero _⟩

/-- Test (`HH_n(ℤ) = 0` for `n > 0`): the higher Hochschild homology of `ℤ` vanishes, in
particular `HH_1(ℤ) = 0`. -/
theorem hochschildHomology_unitCyclicBar_isZero_homology (n : ℕ) (hn : n ≠ 0) :
    Limits.IsZero ((hochschildHomology unitResolution
      (unitCyclicBar (SimplexCategoryᵒᵖ ⥤ ModuleCat.{0} ℤ))).homology n) :=
  ((ChainComplex.alternatingConst_exactAt _ n hn).isZero_homology).of_iso
    ((HomologicalComplex.homologyFunctor _ _ n).mapIso hochschildHomologyUnitIso)

/-- The polynomial ring `ℤ[X]` as an object of `ModuleCat ℤ`. -/
abbrev polyZ : ModuleCat.{0} ℤ := ModuleCat.of ℤ (Polynomial ℤ)

/-- The ring structure of `ℤ[X]` (a monoid in `ModuleCat ℤ`). -/
instance : MonObj polyZ :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℤ (Polynomial ℤ))

/-- A ring `X` as a constant simplicial ring (a monoid in `Δᵒᵖ ⥤ ModuleCat ℤ`). -/
instance constMonObj (X : ModuleCat.{0} ℤ) [MonObj X] :
    MonObj ((Functor.const SimplexCategoryᵒᵖ).obj X) where
  one := { app := fun _ => η[X] }
  mul := { app := fun _ => μ[X] }
  one_mul := NatTrans.ext (funext fun _ => MonObj.one_mul X)
  mul_one := NatTrans.ext (funext fun _ => MonObj.mul_one X)
  mul_assoc := NatTrans.ext (funext fun _ => MonObj.mul_assoc X)

/-- The ring automorphism `X ↦ X + 1` of `ℤ[X]`. -/
def polyShift : polyZ ⟶ polyZ :=
  ModuleCat.ofHom (Polynomial.algEquivAevalXAddC (1 : ℤ)).toLinearEquiv.toLinearMap

/-- Degenerate example: `ℤ[X]` resolved by the constant
simplicial ring `ℤ[X]` with augmentation the ring automorphism `X ↦ X + 1`. All faces and
degeneracies are identities and `ε` is invertible, so this is isomorphic to the identity
resolution of `ℤ[X]`; the non-degenerate example is `groupRingEGResolution`. -/
def polyShiftResolution :
    FlatSimplicialResolution polyZ ((Functor.const SimplexCategoryᵒᵖ).obj polyZ) where
  ε := (Functor.const SimplexCategoryᵒᵖ).map polyShift
  ε_one _ := ModuleCat.hom_ext (LinearMap.ext_ring (by
    change Polynomial.aeval (Polynomial.X + 1) (algebraMap ℤ (Polynomial ℤ) 1) =
      algebraMap ℤ (Polynomial ℤ) 1
    rw [map_one, map_one]))
  ε_mul _ := ModuleCat.MonoidalCategory.tensor_ext fun (a b : Polynomial ℤ) => by
    change Polynomial.aeval (Polynomial.X + 1) (a * b) =
      Polynomial.aeval (Polynomial.X + 1) a * Polynomial.aeval (Polynomial.X + 1) b
    exact map_mul _ a b
  flat _ := inferInstanceAs (Module.Flat ℤ (Polynomial ℤ))
  quasiIso := by
    have : IsIso polyShift :=
      (LinearEquiv.toModuleIso (Polynomial.algEquivAevalXAddC (1 : ℤ)).toLinearEquiv).isIso_hom
    infer_instance

/-- Characterisation: the augmentation of `polyShiftResolution` is not the identity
(`X ↦ X + 1`); it is still an automorphism, so the resolution is degenerate. -/
theorem polyShiftResolution_ε_ne_id : polyShiftResolution.ε ≠ 𝟙 _ := by
  intro h
  have h1 := congrArg (fun f : (Functor.const SimplexCategoryᵒᵖ).obj polyZ ⟶ _ =>
    (f.app (op ⦋0⦌)).hom (Polynomial.X : Polynomial ℤ)) h
  change Polynomial.aeval (Polynomial.X + 1) (Polynomial.X : Polynomial ℤ) = Polynomial.X at h1
  rw [Polynomial.aeval_X] at h1
  have h2 := congrArg (Polynomial.eval 0) h1
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, zero_add] at h2
  exact one_ne_zero h2

/-- The cyclic group of order two, `G = C₂`, written multiplicatively. -/
abbrev CyclicTwo : Type := Multiplicative (ZMod 2)

/-- Mathlib's augmented simplicial `ℤ`-module `ℤ[EG] → ℤ[*]`, the free `ℤ`-module on the
Čech nerve `[n] ↦ G^{n+1}` of `G → *` (the simplicial set `EG`), for `G = C₂`. -/
abbrev groupRingEGAug : SimplicialObject.Augmented (ModuleCat.{0} ℤ) :=
  classifyingSpaceUniversalCover.compForgetAugmented.toModule ℤ CyclicTwo

/-- The simplicial group ring `ℤ[EG]`, `[n] ↦ ℤ[G^{n+1}]`, faces and degeneracies induced by
`x ↦ x ∘ θ` on `G^{n+1}`. -/
abbrev groupRingEG : SimplexCategoryᵒᵖ ⥤ ModuleCat.{0} ℤ := groupRingEGAug.left

/-- The group ring structure of `ℤ[G^{n+1}]` (a monoid in `ModuleCat ℤ`). -/
instance groupRingEGObjMonObj (n : SimplexCategoryᵒᵖ) : MonObj (groupRingEG.obj n) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj
    (AlgCat.of ℤ (MonoidAlgebra ℤ (Fin (n.unop.len + 1) → CyclicTwo)))

/-- `x ↦ x ∘ θ` as a group homomorphism `G^{m+1} → G^{n+1}`. -/
def groupRingEGPrecomp {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    (Fin (m.unop.len + 1) → CyclicTwo) →* (Fin (n.unop.len + 1) → CyclicTwo) where
  toFun x := x ∘ f.unop.toOrderHom
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `ℤ[EG]` is a simplicial ring (its simplicial maps are ring homomorphisms). -/
instance : MonObj groupRingEG where
  one :=
    { app := fun n => η[groupRingEG.obj n]
      naturality := fun m n f => ModuleCat.hom_ext (LinearMap.ext_ring (by
        change (MonoidAlgebra.single 1 1 : MonoidAlgebra ℤ (Fin (n.unop.len + 1) → CyclicTwo)) =
          MonoidAlgebra.mapDomain (groupRingEGPrecomp f) (MonoidAlgebra.single 1 1)
        rw [MonoidAlgebra.mapDomain_single, map_one])) }
  mul :=
    { app := fun n => μ[groupRingEG.obj n]
      naturality := fun m n f => ModuleCat.MonoidalCategory.tensor_ext
        fun (a b : MonoidAlgebra ℤ (Fin (m.unop.len + 1) → CyclicTwo)) => by
          change MonoidAlgebra.mapDomain (groupRingEGPrecomp f) a *
              MonoidAlgebra.mapDomain (groupRingEGPrecomp f) b =
            MonoidAlgebra.mapDomain (groupRingEGPrecomp f) (a * b)
          exact (MonoidAlgebra.mapDomain_mul (groupRingEGPrecomp f) a b).symm }
  one_mul := NatTrans.ext (funext fun n => MonObj.one_mul (groupRingEG.obj n))
  mul_one := NatTrans.ext (funext fun n => MonObj.mul_one (groupRingEG.obj n))
  mul_assoc := NatTrans.ext (funext fun n => MonObj.mul_assoc (groupRingEG.obj n))

/-- The augmentation `ℤ[G^{n+1}] → ℤ`, `g ↦ 1`, as a ring homomorphism. -/
def groupRingEGAugmentation (n : SimplexCategoryᵒᵖ) :
    MonoidAlgebra ℤ (Fin (n.unop.len + 1) → CyclicTwo) →ₐ[ℤ] ℤ :=
  MonoidAlgebra.lift ℤ ℤ _ 1

/-- The augmentation `ℤ[EG] → ℤ` of simplicial rings (target constant). -/
def groupRingEGε :
    groupRingEG ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (𝟙_ (ModuleCat.{0} ℤ)) where
  app n := ModuleCat.ofHom (groupRingEGAugmentation n).toLinearMap
  naturality m n f := ModuleCat.hom_ext (MonoidAlgebra.lhom_ext'
    fun (x : Fin (m.unop.len + 1) → CyclicTwo) => LinearMap.ext_ring (by
      change groupRingEGAugmentation n
          (MonoidAlgebra.mapDomain (groupRingEGPrecomp f) (MonoidAlgebra.single x 1)) =
        groupRingEGAugmentation m (MonoidAlgebra.single x 1)
      rw [MonoidAlgebra.mapDomain_single]
      simp only [groupRingEGAugmentation, MonoidAlgebra.lift_single, MonoidHom.one_apply,
        smul_eq_mul]))

open Limits in
/-- `ℤ[*] ≅ ℤ`, the point of Mathlib's augmented object. -/
def groupRingEGPointIso : groupRingEGAug.right ≅ 𝟙_ (ModuleCat.{0} ℤ) :=
  letI : Unique (⊤_ Type) := Types.terminalIso.toEquiv.unique
  ((MonoidAlgebra.coeffLinearEquiv ℤ (M := ⊤_ Type)).trans
    (Finsupp.uniqueLinearEquiv ℤ ℤ default)).toModuleIso

open Limits in
/-- `ℤ[*] ≅ ℤ` sends the point to `1`. -/
theorem groupRingEGPointIso_hom_single (t : ⊤_ Type) :
    groupRingEGPointIso.hom.hom (MonoidAlgebra.single t 1 : MonoidAlgebra ℤ (⊤_ Type)) =
      1 := by
  have : Subsingleton (⊤_ Type) := Types.terminalIso.toEquiv.subsingleton
  change (MonoidAlgebra.single t (1 : ℤ)).coeff _ = 1
  rw [Subsingleton.elim t (Types.terminalIso.toEquiv.unique.default)]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_eq_same]

/-- The map of augmented simplicial objects `(ℤ[EG] → ℤ[*]) ⟶ (const ℤ → ℤ)`, `ε` on the
simplicial part and `ℤ[*] ≅ ℤ` on the point. -/
def groupRingEGAugHom :
    groupRingEGAug ⟶ SimplicialObject.Augmented.const.obj (𝟙_ (ModuleCat.{0} ℤ)) where
  left := groupRingEGε
  right := groupRingEGPointIso.hom
  w := NatTrans.ext (funext fun n => ModuleCat.hom_ext
    (MonoidAlgebra.lhom_ext' fun (x : Fin (n.unop.len + 1) → CyclicTwo) => LinearMap.ext_ring (by
      change groupRingEGAugmentation n (MonoidAlgebra.single x 1) =
        groupRingEGPointIso.hom.hom ((groupRingEGAug.hom.app n).hom (MonoidAlgebra.single x 1))
      change _ = groupRingEGPointIso.hom.hom (MonoidAlgebra.mapDomain _ (MonoidAlgebra.single x 1))
      erw [MonoidAlgebra.mapDomain_single, groupRingEGPointIso_hom_single]
      simp only [groupRingEGAugmentation, MonoidAlgebra.lift_single, MonoidHom.one_apply,
        Int.zsmul_eq_mul, _root_.mul_one])))

/-- Non-degenerate example: `ℤ` resolved by the simplicial group ring `ℤ[EG]`, `[n] ↦ ℤ[G^{n+1}]`,
`G = C₂`, with the augmentation `g ↦ 1`. It is not constant (`groupRingEG_δ_zero_not_isIso`), its
augmentation is not invertible (`groupRingEGResolution_ε_not_isIso`), each level is free, and the
quasi-isomorphism comes from the extra degeneracy of the augmented Čech nerve of `G → *`
(`Arrow.AugmentedCechNerve.extraDegeneracy`, transported by `ExtraDegeneracy.map` along the free
`ℤ`-module functor in Mathlib's `extraDegeneracyCompForgetAugmentedToModule`, then
`ExtraDegeneracy.homotopyEquiv`), compared with that of the constant resolution. -/
def groupRingEGResolution : FlatSimplicialResolution (𝟙_ (ModuleCat.{0} ℤ)) groupRingEG where
  ε := groupRingEGε
  ε_one n := ModuleCat.hom_ext (LinearMap.ext_ring (by
    change groupRingEGAugmentation n (algebraMap ℤ _ 1) = 1
    rw [map_one, map_one]))
  ε_mul n := ModuleCat.MonoidalCategory.tensor_ext
    fun (a b : MonoidAlgebra ℤ (Fin (n.unop.len + 1) → CyclicTwo)) => by
      change groupRingEGAugmentation n (a * b) =
        groupRingEGAugmentation n a * groupRingEGAugmentation n b
      exact map_mul _ a b
  flat n := inferInstanceAs (Module.Flat ℤ (MonoidAlgebra ℤ (Fin (n.unop.len + 1) → CyclicTwo)))
  quasiIso := by
    have h1 : QuasiIso (AlgebraicTopology.AlternatingFaceMapComplex.ε.app groupRingEGAug) :=
      (SimplicialObject.Augmented.ExtraDegeneracy.homotopyEquiv
        (classifyingSpaceUniversalCover.extraDegeneracyCompForgetAugmentedToModule ℤ
          CyclicTwo)).quasiIso_hom
    have h2 : QuasiIso (AlgebraicTopology.AlternatingFaceMapComplex.ε.app
        (SimplicialObject.Augmented.const.obj (𝟙_ (ModuleCat.{0} ℤ)))) :=
      (SimplicialObject.Augmented.ExtraDegeneracy.homotopyEquiv
        (SimplicialObject.Augmented.ExtraDegeneracy.const (𝟙_ (ModuleCat.{0} ℤ)))).quasiIso_hom
    have hw := (AlgebraicTopology.AlternatingFaceMapComplex.ε (C := ModuleCat.{0} ℤ)).naturality
      groupRingEGAugHom
    have h3 : QuasiIso
        ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℤ)).map groupRingEGε ≫
          AlgebraicTopology.AlternatingFaceMapComplex.ε.app
            (SimplicialObject.Augmented.const.obj (𝟙_ (ModuleCat.{0} ℤ)))) := by
      have : IsIso ((SimplicialObject.Augmented.point ⋙
          ChainComplex.single₀ (ModuleCat.{0} ℤ)).map groupRingEGAugHom) :=
        inferInstanceAs
          (IsIso ((ChainComplex.single₀ (ModuleCat.{0} ℤ)).map groupRingEGPointIso.hom))
      erw [hw]
      infer_instance
    exact quasiIso_of_comp_right (hφ := h2) (hφφ' := h3) _ _

/-- Non-degenerate: the augmentation of `groupRingEGResolution` is not invertible
(`g − 1 ↦ 0` in `ℤ[C₂] → ℤ`). -/
theorem groupRingEGResolution_ε_not_isIso : ¬ IsIso groupRingEGResolution.ε := by
  intro _
  have hinj := (ModuleCat.mono_iff_injective (groupRingEGResolution.ε.app (op ⦋0⦌))).1
    inferInstance
  have h := hinj (a₁ := (MonoidAlgebra.single (fun _ => Multiplicative.ofAdd 1) 1 :
      MonoidAlgebra ℤ (Fin 1 → CyclicTwo)))
    (a₂ := (MonoidAlgebra.single 1 1 : MonoidAlgebra ℤ (Fin 1 → CyclicTwo)))
    (by change groupRingEGAugmentation _ _ = groupRingEGAugmentation _ _
        simp only [groupRingEGAugmentation, MonoidAlgebra.lift_single, MonoidHom.one_apply,
          smul_eq_mul])
  have h' := congrFun ((MonoidAlgebra.single_left_inj one_ne_zero).1 h) 0
  exact absurd h' (by decide)

/-- Non-degenerate: `ℤ[EG]` is not constant: `d₀ : ℤ[G²] → ℤ[G]`, `(g₀, g₁) ↦ g₁`, identifies
`(g, 1)` with `(1, 1)`. -/
theorem groupRingEG_δ_zero_not_isIso : ¬ IsIso (SimplicialObject.δ groupRingEG (n := 0) 0) := by
  intro _
  have hinj := (ModuleCat.mono_iff_injective (SimplicialObject.δ groupRingEG (n := 0) 0)).1
    inferInstance
  have h := hinj (a₁ := (MonoidAlgebra.single ![Multiplicative.ofAdd 1, 1] 1 :
      MonoidAlgebra ℤ (Fin 2 → CyclicTwo)))
    (a₂ := (MonoidAlgebra.single 1 1 : MonoidAlgebra ℤ (Fin 2 → CyclicTwo)))
    (by
      change MonoidAlgebra.mapDomain _ _ = MonoidAlgebra.mapDomain _ _
      erw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single]
      congr 1
      funext i
      fin_cases i
      rfl)
  have h' := congrFun ((MonoidAlgebra.single_left_inj one_ne_zero).1 h) 0
  exact absurd h' (by decide)

end CategoryTheory.MonObj

namespace Monoid

/-- The `0`-th coordinate of `t_{n+1}` is the last coordinate. -/
theorem cyclicBarSimplexEquiv_cyclicOperator_zero (M : Type u) [Monoid M] (n : ℕ)
    (x : CyclicBarSimplex M (n + 1)) :
    cyclicBarSimplexEquiv M (n + 1) (cyclicOperator M x) 0 =
      cyclicBarSimplexEquiv M (n + 1) x (Fin.last (n + 1)) := by
  rw [cyclicBarSimplexEquiv_cyclicOperator, Function.comp_apply, finRotate_symm_zero]

/-- `(finRotate (n + 2))⁻¹ (a + 1) = a`. -/
theorem finRotate_symm_succ_eq_castSucc {n : ℕ} (a : Fin (n + 1)) :
    (finRotate (n + 2)).symm a.succ = a.castSucc := by
  rw [Equiv.symm_apply_eq, finRotate_apply, Fin.coeSucc_eq_succ]

/-- The `(a + 1)`-st coordinate of `t_{n+1}` is the `a`-th coordinate. -/
theorem cyclicBarSimplexEquiv_cyclicOperator_succ (M : Type u) [Monoid M] (n : ℕ)
    (x : CyclicBarSimplex M (n + 1)) (a : Fin (n + 1)) :
    cyclicBarSimplexEquiv M (n + 1) (cyclicOperator M x) a.succ =
      cyclicBarSimplexEquiv M (n + 1) x a.castSucc := by
  rw [cyclicBarSimplexEquiv_cyclicOperator, Function.comp_apply, finRotate_symm_succ_eq_castSucc]

/-- The last coordinate of `t_{n+1}` is the coordinate before the last. -/
theorem cyclicBarSimplexEquiv_cyclicOperator_last (M : Type u) [Monoid M] (n : ℕ)
    (x : CyclicBarSimplex M (n + 1)) :
    cyclicBarSimplexEquiv M (n + 1) (cyclicOperator M x) (Fin.last (n + 1)) =
      cyclicBarSimplexEquiv M (n + 1) x (Fin.last n).castSucc := by
  rw [← Fin.succ_last, cyclicBarSimplexEquiv_cyclicOperator_succ]

/-- An inner face `dₖ` (`1 ≤ k ≤ n`) keeps the closing arrow `m₀`. -/
theorem cyclicBarSimplexEquiv_cyclicBar_δ_inner_zero (M : Type u) [Monoid M]
    [TopologicalSpace M] [ContinuousMul M] (n : ℕ) (i : Fin n) (x : CyclicBarSimplex M (n + 1)) :
    cyclicBarSimplexEquiv M n (((cyclicBar M).δ (n := n) i.succ.castSucc).hom x) 0 =
      cyclicBarSimplexEquiv M (n + 1) x 0 := by
  change cyclicBarSimplexEquiv M n
    (CyclicBarSimplex.map (SimplexCategory.δ (n := n) i.succ.castSucc).toOrderHom x) 0 = _
  have h1 : (SimplexCategory.δ (n := n) i.succ.castSucc).toOrderHom (Fin.last n) =
      Fin.last (n + 1) :=
    Fin.succAbove_of_le_castSucc _ _ (Fin.le_castSucc_iff.2 (by
      rw [Fin.succ_last]; exact Fin.castSucc_lt_last _))
  have h2 : (SimplexCategory.δ (n := n) i.succ.castSucc).toOrderHom 0 = 0 :=
    (Fin.succAbove_of_castSucc_lt _ (0 : Fin (n + 1))
      (Fin.castSucc_lt_castSucc_iff.2 i.succ_pos)).trans (Fin.ext rfl)
  show MulOpposite.unop (α := M) (x.1.map (homOfLE _) ≫ x.2 ≫ x.1.map (homOfLE _)) =
    MulOpposite.unop x.2
  rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul, MulOpposite.unop_mul, MulOpposite.unop_mul]
  exact (congrArg₂ (· * ·) (chain_map_self x.1 _ h1)
    (congrArg (_ * ·) (chain_map_self x.1 _ h2.symm))).trans (by rw [one_mul, mul_one])

/-- An inner face `dₖ` keeps the arrow `mₐ₊₁` for `a + 1 < k`. -/
theorem cyclicBarSimplexEquiv_cyclicBar_δ_inner_lt (M : Type u) [Monoid M]
    [TopologicalSpace M] [ContinuousMul M] (n : ℕ) (i a : Fin n) (h : a < i)
    (x : CyclicBarSimplex M (n + 1)) :
    cyclicBarSimplexEquiv M n (((cyclicBar M).δ (n := n) i.succ.castSucc).hom x) a.succ =
      cyclicBarSimplexEquiv M (n + 1) x a.succ.castSucc := by
  change cyclicBarSimplexEquiv M n
    (CyclicBarSimplex.map (SimplexCategory.δ (n := n) i.succ.castSucc).toOrderHom x) a.succ = _
  rw [cyclicBarSimplexEquiv_succ]
  show _ = cyclicBarSimplexEquiv M (n + 1) x a.castSucc.succ
  rw [cyclicBarSimplexEquiv_succ]
  refine chain_map_congr x.1 _ _ ?_ ?_
  · exact Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2
      (Fin.castSucc_lt_iff_succ_le.2 (Fin.succ_le_succ_iff.2 h.le)))
  · exact Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2
      (Fin.succ_lt_succ_iff.2 h))

/-- An inner face `dₖ` sends the arrow `mₐ₊₂` to place `a + 1` for `a + 1 > k`. -/
theorem cyclicBarSimplexEquiv_cyclicBar_δ_inner_gt (M : Type u) [Monoid M]
    [TopologicalSpace M] [ContinuousMul M] (n : ℕ) (i a : Fin n) (h : i < a)
    (x : CyclicBarSimplex M (n + 1)) :
    cyclicBarSimplexEquiv M n (((cyclicBar M).δ (n := n) i.succ.castSucc).hom x) a.succ =
      cyclicBarSimplexEquiv M (n + 1) x a.succ.succ := by
  change cyclicBarSimplexEquiv M n
    (CyclicBarSimplex.map (SimplexCategory.δ (n := n) i.succ.castSucc).toOrderHom x) a.succ = _
  rw [cyclicBarSimplexEquiv_succ, cyclicBarSimplexEquiv_succ]
  refine chain_map_congr x.1 _ _ ?_ ?_
  · exact Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2
      (Fin.succ_le_castSucc_iff.2 h))
  · exact Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2
      (Fin.succ_le_succ_iff.2 h.le))

end Monoid

namespace Monoid

/-- Characterisation (Connes): `d_{i+1} t_{n+1} = t_n d_i` on `B^cyc_{n+1} M`, for every `n` and
every `i ≤ n`. -/
theorem cyclicBar_δ_succ_comp_cyclicOperator (M : Type u) [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] (n : ℕ) (i : Fin (n + 1)) (x : CyclicBarSimplex M (n + 1)) :
    ((cyclicBar M).δ (n := n) i.succ).hom (cyclicOperator M x) =
      cyclicOperator M (n := n) (((cyclicBar M).δ (n := n) i.castSucc).hom x) := by
  apply (cyclicBarSimplexEquiv M n).injective
  refine Eq.trans ?_ (cyclicBarSimplexEquiv_cyclicOperator M n _).symm
  funext j
  rw [Function.comp_apply]
  cases n with
  | zero =>
    obtain rfl : i = 0 := (inferInstance : Subsingleton (Fin 1)).elim _ _
    obtain rfl : j = 0 := (inferInstance : Subsingleton (Fin 1)).elim _ _
    have e1 : (0 : Fin (0 + 1)).succ = Fin.last (0 + 1) := rfl
    have e2 : (0 : Fin (0 + 1)).castSucc = 0 := rfl
    have e3 : (finRotate (0 + 1)).symm 0 = 0 := (inferInstance : Subsingleton (Fin 1)).elim _ _
    rw [e1, e2, e3, cyclicBarSimplexEquiv_cyclicBar_δ_last,
      cyclicBarSimplexEquiv_cyclicBar_δ_zero, Fin.cons_zero, Fin.cons_zero,
      cyclicBarSimplexEquiv_cyclicOperator_last, cyclicBarSimplexEquiv_cyclicOperator_zero]
    rfl
  | succ n =>
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [Fin.succ_last, cyclicBarSimplexEquiv_cyclicBar_δ_last]
    have e : (Fin.last (n + 1)).castSucc = (Fin.last n).succ.castSucc := rfl
    rw [e]
    refine Fin.cases ?_ (fun a => ?_) j
    · rw [Fin.cons_zero, cyclicBarSimplexEquiv_cyclicOperator_last,
        cyclicBarSimplexEquiv_cyclicOperator_zero, finRotate_symm_zero, ← Fin.succ_last,
        cyclicBarSimplexEquiv_cyclicBar_δ_inner]
      rfl
    · rw [Fin.cons_succ, cyclicBarSimplexEquiv_cyclicOperator_succ,
        finRotate_symm_succ_eq_castSucc]
      refine Fin.cases ?_ (fun b => ?_) a
      · rw [Fin.castSucc_zero, cyclicBarSimplexEquiv_cyclicBar_δ_inner_zero]
        rfl
      · rw [← Fin.succ_castSucc b, cyclicBarSimplexEquiv_cyclicBar_δ_inner_lt _ _ _ _
          (Fin.castSucc_lt_last b)]
  · rw [Fin.succ_castSucc k]
    refine Fin.cases ?_ (fun m => ?_) k
    · rw [Fin.castSucc_zero, Fin.castSucc_zero]
      refine Fin.cases ?_ (fun a => ?_) j
      · rw [cyclicBarSimplexEquiv_cyclicBar_δ_inner_zero,
          cyclicBarSimplexEquiv_cyclicOperator_zero, finRotate_symm_zero,
          cyclicBarSimplexEquiv_cyclicBar_δ_zero, ← Fin.succ_last n, Fin.cons_succ]
        rfl
      · rw [finRotate_symm_succ_eq_castSucc, cyclicBarSimplexEquiv_cyclicBar_δ_zero]
        refine Fin.cases ?_ (fun b => ?_) a
        · rw [cyclicBarSimplexEquiv_cyclicBar_δ_inner, Fin.castSucc_zero, Fin.cons_zero,
            cyclicBarSimplexEquiv_cyclicOperator_succ, cyclicBarSimplexEquiv_cyclicOperator_succ]
          rfl
        · rw [cyclicBarSimplexEquiv_cyclicBar_δ_inner_gt _ _ _ _ (Fin.succ_pos b),
            ← Fin.succ_castSucc b, Fin.cons_succ, cyclicBarSimplexEquiv_cyclicOperator_succ]
          rfl
    · have e : (m.succ.castSucc.castSucc : Fin (n + 3)) = m.castSucc.succ.castSucc := rfl
      rw [e]
      refine Fin.cases ?_ (fun a => ?_) j
      · rw [cyclicBarSimplexEquiv_cyclicBar_δ_inner_zero,
          cyclicBarSimplexEquiv_cyclicOperator_zero, finRotate_symm_zero, ← Fin.succ_last n,
          cyclicBarSimplexEquiv_cyclicBar_δ_inner_gt _ _ _ _ (Fin.castSucc_lt_last m)]
        rfl
      · rw [finRotate_symm_succ_eq_castSucc]
        refine Fin.cases ?_ (fun b => ?_) a
        · rw [cyclicBarSimplexEquiv_cyclicBar_δ_inner_lt _ _ _ _ (Fin.succ_pos m),
            Fin.castSucc_zero, cyclicBarSimplexEquiv_cyclicBar_δ_inner_zero]
          rfl
        · rw [← Fin.succ_castSucc b]
          rcases lt_trichotomy b m with h | rfl | h
          · rw [cyclicBarSimplexEquiv_cyclicBar_δ_inner_lt _ _ _ _ (Fin.succ_lt_succ_iff.2 h),
              cyclicBarSimplexEquiv_cyclicBar_δ_inner_lt _ _ _ _
                (Fin.castSucc_lt_castSucc_iff.2 h)]
            rfl
          · rw [cyclicBarSimplexEquiv_cyclicBar_δ_inner, cyclicBarSimplexEquiv_cyclicBar_δ_inner]
            rfl
          · rw [cyclicBarSimplexEquiv_cyclicBar_δ_inner_gt _ _ _ _ (Fin.succ_lt_succ_iff.2 h),
              cyclicBarSimplexEquiv_cyclicBar_δ_inner_gt _ _ _ _
                (Fin.castSucc_lt_castSucc_iff.2 h)]
            rfl

end Monoid
