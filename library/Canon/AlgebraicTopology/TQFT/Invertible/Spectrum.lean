import Canon.AlgebraicTopology.Bordism.MadsenTillmann.Stable
import Canon.AlgebraicTopology.Spectrum.AndersonDual
import Canon.AlgebraicTopology.Spectrum.AndersonDual.RealStructure
import Canon.AlgebraicTopology.Spectrum.AndersonDual.Twisted
import Canon.Topology.FiberBundle.Principal
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Separation.CompletelyRegular

universe u

open CategoryTheory MulOpposite Topology unitInterval Prespectrum

noncomputable section

section Stiefel

open Matrix

private def Matrix.stiefelStab {m : ℕ} (A : Matrix (Fin m ⊕ Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j => Fin.lastCases (motive := fun _ => ℝ)
    (if i = Sum.inl (Fin.last m) then 1 else 0) (fun k => snocSum (fun l => A l k) 0 0 i) j

theorem Matrix.stiefelStab_mulVec_snoc {m : ℕ} (A : Matrix (Fin m ⊕ Fin m) (Fin m) ℝ)
    (w : Fin m → ℝ) (a : ℝ) :
    stiefelStab A *ᵥ Fin.snoc (α := fun _ => ℝ) w a = snocSum (A *ᵥ w) a 0 := by
  funext i
  rcases i with i | i <;> induction i using Fin.lastCases <;>
    simp only [mulVec, dotProduct, stiefelStab, snocSum, of_apply, Sum.inl.injEq,
      Fin.castSucc_ne_last, reduceCtorEq, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last,
      Fin.snoc_castSucc, Function.comp_apply, Fin.sum_univ_castSucc, Fin.lastCases_castSucc,
      Fin.lastCases_last, zero_mul, one_mul, Finset.sum_const_zero, zero_add, add_zero]

theorem Matrix.transpose_stiefelStab_mulVec {m : ℕ} (A : Matrix (Fin m ⊕ Fin m) (Fin m) ℝ)
    (v : Fin m ⊕ Fin m → ℝ) (a b : ℝ) :
    (stiefelStab A)ᵀ *ᵥ snocSum v a b = Fin.snoc (α := fun _ => ℝ) (Aᵀ *ᵥ v) a := by
  funext j
  induction j using Fin.lastCases <;>
    simp only [mulVec, dotProduct, stiefelStab, snocSum, transpose_apply, of_apply,
      Fin.lastCases_last, Fin.lastCases_castSucc, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Function.comp_apply, Fin.snoc_last,
      add_zero]

theorem Matrix.stiefelStab_mem_stiefel {m : ℕ} {A : Matrix (Fin m ⊕ Fin m) (Fin m) ℝ}
    (hA : A ∈ stiefel _ m) : stiefelStab A ∈ stiefel _ (m + 1) := by
  have hA : Aᵀ * A = 1 := hA
  refine ext_iff_mulVec.2 fun x => ?_
  rw [← Fin.snoc_init_self x, ← mulVec_mulVec, stiefelStab_mulVec_snoc,
    transpose_stiefelStab_mulVec, mulVec_mulVec, hA, one_mulVec, one_mulVec]

theorem Matrix.stiefelStab_mul_stabilize {m : ℕ} (A : Matrix (Fin m ⊕ Fin m) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) :
    stiefelStab (A * R) = stiefelStab A * Matrix.stabilize 1 R := by
  refine ext_iff_mulVec.2 fun x => ?_
  have hR : Matrix.stabilize 1 R *ᵥ Fin.snoc (α := fun _ => ℝ) (Fin.init x) (x (Fin.last m)) =
      Fin.snoc (α := fun _ => ℝ) (R *ᵥ Fin.init x) (x (Fin.last m)) := by
    funext j
    induction j using Fin.lastCases <;>
      simp only [Matrix.stabilize, reindex_apply, MonoidHom.coe_mk, OneHom.coe_mk,
        submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_def, fromBlocks_mulVec,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, zero_mulVec, add_zero,
        one_mulVec, zero_add, finSumFinEquiv_symm_last, finSumFinEquiv_symm_apply_castSucc,
        Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last,
        show ∀ k : Fin m, Fin.castAdd 1 k = k.castSucc from fun _ => rfl,
        show Fin.natAdd m (0 : Fin 1) = Fin.last m from rfl]
  rw [← Fin.snoc_init_self x, ← mulVec_mulVec, hR, stiefelStab_mulVec_snoc,
    stiefelStab_mulVec_snoc, mulVec_mulVec]

theorem Matrix.continuous_stiefelStab {m : ℕ} :
    Continuous fun A : Matrix (Fin m ⊕ Fin m) (Fin m) ℝ => stiefelStab A :=
  continuous_pi fun i => continuous_pi fun j => by
    induction j using Fin.lastCases with
    | last => simp only [stiefelStab, of_apply, Fin.lastCases_last]; exact continuous_const
    | cast k =>
      simp only [stiefelStab, of_apply, Fin.lastCases_castSucc]
      rcases i with i | i <;> induction i using Fin.lastCases <;>
        simp only [snocSum, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
          Function.comp_apply] <;>
        first
        | exact continuous_const
        | exact (continuous_apply k).comp (continuous_apply _)

/-- Groups `H m` over the orthogonal groups, each the pullback of the next. -/
structure StableSymmetrySystem where
  /-- The groups. -/
  H : ℕ → Type
  /-- The group structures. -/
  [group : ∀ m, Group (H m)]
  /-- The homomorphisms to the orthogonal groups. -/
  ρ : ∀ m, H m →* Matrix.orthogonalGroup (Fin m) ℝ
  /-- The stabilization homomorphisms. -/
  i : ∀ m, H m →* H (m + 1)
  /-- Stabilization lies over that of the orthogonal groups. -/
  ρ_i : ∀ m x, (ρ (m + 1) (i m x) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
    Matrix.stabilize 1 (ρ m x : Matrix (Fin m) (Fin m) ℝ)
  /-- The stabilization squares are pullbacks. -/
  existsUnique_i : ∀ m (y : H (m + 1)) (R : Matrix.orthogonalGroup (Fin m) ℝ),
    (ρ (m + 1) y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
      Matrix.stabilize 1 (R : Matrix (Fin m) (Fin m) ℝ) → ∃! x, i m x = y ∧ ρ m x = R

instance (S : StableSymmetrySystem) (m : ℕ) : Group (S.H m) := S.group m

/-- Contractible spaces with free actions of the groups `H m`, with equivariant maps between
them. -/
structure StableSymmetrySystem.GrassmannModel (S : StableSymmetrySystem)
    [∀ m, TopologicalSpace (S.H m)] where
  /-- The universal spaces. -/
  E : ℕ → Type u
  /-- Their topologies. -/
  [topologicalSpace : ∀ m, TopologicalSpace (E m)]
  /-- The actions. -/
  [mulAction : ∀ m, MulAction (S.H m) (E m)]
  /-- The actions are continuous. -/
  [continuousSMul : ∀ m, ContinuousSMul (S.H m) (E m)]
  /-- The spaces are contractible. -/
  [contractibleSpace : ∀ m, ContractibleSpace (E m)]
  /-- The spaces are completely regular. -/
  [t35Space : ∀ m, T35Space (E m)]
  /-- The actions are free. -/
  eq_one_of_smul_eq : ∀ m (x : S.H m) (e : E m), x • e = e → x = 1
  /-- The stabilization maps. -/
  g : ∀ m, C(E m, E (m + 1))
  /-- The stabilization maps are equivariant. -/
  g_smul : ∀ m (x : S.H m) (e : E m), g m (x • e) = S.i m x • g m e

namespace StableSymmetrySystem.GrassmannModel

variable {S : StableSymmetrySystem} [∀ m, TopologicalSpace (S.H m)] (M : S.GrassmannModel.{u})

instance (m : ℕ) : TopologicalSpace (M.E m) := M.topologicalSpace m

instance (m : ℕ) : MulAction (S.H m) (M.E m) := M.mulAction m

instance (m : ℕ) : ContinuousSMul (S.H m) (M.E m) := M.continuousSMul m

instance (m : ℕ) : ContractibleSpace (M.E m) := M.contractibleSpace m

instance (m : ℕ) : T35Space (M.E m) := M.t35Space m

/-- The stabilization maps of the classifying spaces. -/
def stab (q : ℕ) : C(StiefelBorel (Fin q ⊕ Fin q) (S.ρ q) (M.E q),
    StiefelBorel (Fin (q + 1) ⊕ Fin (q + 1)) (S.ρ (q + 1)) (M.E (q + 1))) :=
  ⟨Quot.lift (fun a => Quot.mk _
      (⟨stiefelStab a.1.1, stiefelStab_mem_stiefel a.1.2⟩, M.g q a.2)) (by
      rintro ⟨⟨A, hA⟩, e⟩ ⟨⟨B, hB⟩, e'⟩ ⟨x, hAB, he⟩
      have hAB : A = B * (S.ρ q x : Matrix _ _ ℝ) := hAB
      refine Quot.sound ⟨S.i q x, ?_, ?_⟩
      · change stiefelStab A = stiefelStab B * (S.ρ (q + 1) (S.i q x) : Matrix _ _ ℝ)
        rw [S.ρ_i, hAB]
        exact stiefelStab_mul_stabilize B _
      · change S.i q x • M.g q e = M.g q e'
        rw [← M.g_smul, he]),
    continuous_quot_lift _ (continuous_quot_mk.comp
      (((continuous_stiefelStab.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
        _).prodMk ((M.g q).continuous.comp continuous_snd)))⟩

/-- The tower of the universal bundles. -/
def toTower : VirtualBundleTower.{u} 0 where
  X q := StiefelBorel (Fin q ⊕ Fin q) (S.ρ q) (M.E q)
  V q := StiefelBorel.proj _ _ _
  mem q x := by
    induction x using Quot.ind with
    | mk a =>
      obtain ⟨⟨A, hA⟩, e⟩ := a
      have hA : Aᵀ * A = 1 := hA
      refine ⟨show (A * Aᵀ)ᵀ = A * Aᵀ by rw [transpose_mul, transpose_transpose],
        show A * Aᵀ * (A * Aᵀ) = A * Aᵀ by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA, Matrix.one_mul], ?_⟩
      show (A * Aᵀ).trace = _
      rw [trace_mul_comm, hA, trace_one, Fintype.card_fin]
      simp only [add_zero, Int.cast_natCast]
  f q := M.stab q
  compat q x v s t := by
    induction x using Quot.ind with
    | mk a =>
      obtain ⟨⟨A, hA⟩, e⟩ := a
      change (stiefelStab A * (stiefelStab A)ᵀ) *ᵥ snocSum v s t = snocSum ((A * Aᵀ) *ᵥ v) s 0
      rw [← mulVec_mulVec, transpose_stiefelStab_mulVec, stiefelStab_mulVec_snoc, mulVec_mulVec]

/-- The stable Madsen-Tillmann spectrum. -/
def madsenTillmann : Prespectrum.{u} := M.toTower.neg.thomSpectrum

end StableSymmetrySystem.GrassmannModel

end Stiefel

/-- The `n`-fold suspension of a prespectrum, by a shift of its spaces. -/
def Prespectrum.shift (B : Prespectrum.{u}) (n : ℕ) : Prespectrum.{u} where
  space m := B.space (n + m)
  base m := B.base (n + m)
  structMap m := B.structMap (n + m)
  structMap_zero m := B.structMap_zero (n + m)
  structMap_one m := B.structMap_one (n + m)
  structMap_base m := B.structMap_base (n + m)

/-- The `n`-fold suspension of a map of prespectra. -/
def Prespectrum.Hom.shift {B C : Prespectrum.{u}} (f : B ⟶ C) (n : ℕ) :
    Prespectrum.shift B n ⟶ Prespectrum.shift C n :=
  ⟨fun m => f.1 (n + m), fun m => f.2 (n + m), fun m => f.3 (n + m)⟩

namespace Prespectrum

/-- The class of a loop in the homotopy group. -/
private def loopClass {X : Type u} [TopologicalSpace X] {x : X} {k : ℕ}
    (γ : GenLoop (Fin k) X x) : HomotopyGroup (Fin k) X x :=
  Quotient.mk (GenLoop.Homotopic.setoid (Fin k) x) γ

/-- The suspension of a loop in a space of a prespectrum. -/
private def suspendLoop (B : Prespectrum.{u}) {k m : ℕ}
    (γ : GenLoop (Fin k) (B.space m) (B.base m)) :
    GenLoop (Fin (k + 1)) (B.space (m + 1)) (B.base (m + 1)) :=
  ⟨⟨fun t : Fin (k + 1) → I => B.structMap m (t 0, γ.1 fun i => t i.succ),
    (B.structMap m).continuous.comp ((continuous_apply (0 : Fin (k + 1))).prodMk
      (γ.1.continuous.comp (continuous_pi fun i : Fin k => continuous_apply i.succ)))⟩,
    fun t ht => by
      obtain ⟨i, hi⟩ := ht
      change B.structMap m (t 0, γ.1 fun i => t i.succ) = B.base (m + 1)
      induction i using Fin.cases with
      | zero =>
        rcases hi with hi | hi
        · rw [hi]
          exact B.structMap_zero m _
        · rw [hi]
          exact B.structMap_one m _
      | succ j =>
        have h : γ.1 (fun i => t i.succ) = B.base m := GenLoop.boundary γ _ ⟨j, hi⟩
        rw [h]
        exact B.structMap_base m _⟩

/-- The iterated suspensions of a loop in a space of a prespectrum. -/
private def suspendLoops (B : Prespectrum.{u}) {k m : ℕ}
    (γ : GenLoop (Fin k) (B.space m) (B.base m)) :
    ∀ j : ℕ, GenLoop (Fin (k + j)) (B.space (m + j)) (B.base (m + j))
  | 0 => γ
  | j + 1 => suspendLoop B (suspendLoops B γ j)

/-- The image of a loop under a map of prespectra. -/
private def mapLoop {B D : Prespectrum.{u}} (f : B ⟶ D) {k m : ℕ}
    (γ : GenLoop (Fin k) (B.space m) (B.base m)) : GenLoop (Fin k) (D.space m) (D.base m) :=
  ⟨(f.1 m).comp γ.1, fun t ht =>
    (congrArg (f.1 m) (GenLoop.boundary γ t ht)).trans (f.2 m)⟩

/-- The maps of prespectra that are bijective on all stable homotopy groups. -/
private def stableEquivalence : MorphismProperty Prespectrum.{u} := fun B D f =>
  ∀ k m : ℕ,
    (∀ γ γ' : GenLoop (Fin k) (B.space m) (B.base m),
      (∃ j, GenLoop.Homotopic (suspendLoops D (mapLoop f γ) j)
        (suspendLoops D (mapLoop f γ') j)) →
      ∃ j, GenLoop.Homotopic (suspendLoops B γ j) (suspendLoops B γ' j)) ∧
    ∀ δ : GenLoop (Fin k) (D.space m) (D.base m),
      ∃ (j : ℕ) (γ : GenLoop (Fin (k + j)) (B.space (m + j)) (B.base (m + j))),
        GenLoop.Homotopic (mapLoop f γ) (suspendLoops D δ j)

/-- The homomorphisms from the zeroth stable homotopy group of a prespectrum to `A`. -/
private structure Character (B : Prespectrum.{u}) (A : Type*) [CommGroup A] where
  /-- The homomorphisms on the homotopy groups of the spaces. -/
  toHom (n : ℕ) : HomotopyGroup (Fin (n + 1)) (B.space (n + 1)) (B.base (n + 1)) →* A
  /-- They are compatible with suspension. -/
  toHom_suspend (n : ℕ) (γ : GenLoop (Fin (n + 1)) (B.space (n + 1)) (B.base (n + 1))) :
    toHom (n + 1) (loopClass (suspendLoop B γ)) = toHom n (loopClass γ)

/-- A prespectrum that represents the characters with values in `A`. -/
private structure CharacterDual (A : Type) [CommGroup A] where
  /-- The representing prespectrum. -/
  spectrum : Prespectrum.{u}
  /-- Stable maps to it are characters. -/
  equiv (B : Prespectrum.{u}) :
    (stableEquivalence.Q.obj B ⟶ stableEquivalence.Q.obj spectrum) ≃ Character B A
  /-- The bijection is natural. -/
  equiv_map {B D : Prespectrum.{u}} (f : B ⟶ D)
    (g : stableEquivalence.Q.obj D ⟶ stableEquivalence.Q.obj spectrum) (n : ℕ)
    (γ : GenLoop (Fin (n + 1)) (B.space (n + 1)) (B.base (n + 1))) :
    (equiv B (stableEquivalence.Q.map f ≫ g)).toHom n (loopClass γ) =
      (equiv D g).toHom n (loopClass (mapLoop f γ))

/-- The duals for `ℂ` and `ℂˣ` with the exponential map, whose fiber is the Anderson dual. -/
private structure AndersonDual where
  /-- The dual for `ℂˣ`. -/
  units : CharacterDual.{u} ℂˣ
  /-- The dual for `ℂ`. -/
  complex : CharacterDual.{u} (Multiplicative ℂ)
  /-- The exponential map. -/
  exp : complex.spectrum ⟶ units.spectrum
  /-- It induces the exponential on characters. -/
  equiv_exp (B : Prespectrum.{u})
    (g : stableEquivalence.Q.obj B ⟶ stableEquivalence.Q.obj complex.spectrum) (n : ℕ)
    (x : HomotopyGroup (Fin (n + 1)) (B.space (n + 1)) (B.base (n + 1))) :
    (((units.equiv B (g ≫ stableEquivalence.Q.map exp)).toHom n x : ℂˣ) : ℂ) =
      Complex.exp (Multiplicative.toAdd ((complex.equiv B g).toHom n x))

end Prespectrum

variable {S : StableSymmetrySystem} [∀ m, TopologicalSpace (S.H m)]
  [∀ m, IsTopologicalGroup (S.H m)] [∀ m, CompactSpace (S.H m)]

instance Prespectrum.Character.instMul (B : Prespectrum.{u}) (A : Type*) [CommGroup A] :
    Mul (B.Character A) where
  mul χ ψ := ⟨fun n => χ.toHom n * ψ.toHom n, fun n γ => by
    simp only [MonoidHom.mul_apply, χ.toHom_suspend, ψ.toHom_suspend]⟩

namespace VirtualBundleTower

variable {n : ℕ} (T : VirtualBundleTower.{u} (-(n : ℤ)))

def DeformationEquivalent (J : AndersonDual.{u})
    (α₀ α₁ : Prespectrum.shift T.thomSpectrum n ⟶ J.units.spectrum.shift n) : Prop :=
  ∃ (β₀ β₁ : T.thomSpectrum ⟶ J.units.spectrum)
    (ξ : stableEquivalence.Q.obj T.thomSpectrum ⟶ stableEquivalence.Q.obj J.complex.spectrum),
    β₀.shift n = α₀ ∧ β₁.shift n = α₁ ∧
      J.units.equiv _ (stableEquivalence.Q.map β₁) =
        J.units.equiv _ (stableEquivalence.Q.map β₀) *
          J.units.equiv _ (ξ ≫ stableEquivalence.Q.map J.exp)

def IsStable (M : S.GrassmannModel.{u}) (j : Prespectrum.shift T.thomSpectrum n ⟶ M.madsenTillmann)
    {E : Prespectrum.{u}} (F : Prespectrum.shift T.thomSpectrum n ⟶ E) : Prop :=
  ∃ G : stableEquivalence.Q.obj M.madsenTillmann ⟶ stableEquivalence.Q.obj E,
    stableEquivalence.Q.map F = stableEquivalence.Q.map j ≫ G

end VirtualBundleTower

section Stabilization

open Matrix

def StableSymmetrySystem.iterI (S : StableSymmetrySystem) (n q : ℕ) : S.H n →* S.H q :=
  if h : n ≤ q then
    Nat.leRec (motive := fun q _ => S.H n →* S.H q) (MonoidHom.id _)
      (fun k _ φ => (S.i k).comp φ) h
  else 1

theorem StableSymmetrySystem.iterI_self (S : StableSymmetrySystem) (n : ℕ) :
    S.iterI n n = MonoidHom.id _ := by
  rw [StableSymmetrySystem.iterI, dif_pos le_rfl, Nat.leRec_self]

theorem StableSymmetrySystem.iterI_succ (S : StableSymmetrySystem) {n q : ℕ} (h : n ≤ q) :
    S.iterI n (q + 1) = (S.i q).comp (S.iterI n q) := by
  rw [StableSymmetrySystem.iterI, StableSymmetrySystem.iterI, dif_pos h,
    dif_pos (h.trans q.le_succ), Nat.leRec_succ _ _ h]

def ContinuousMap.ofProp {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {p : Prop}
    (F : p → C(α, β)) : C({_x : α // p}, β) :=
  ⟨fun x => F x.2 x.1, by
    by_cases h : p
    · exact (F h).continuous.comp continuous_subtype_val
    · exact continuous_of_const fun x => absurd x.2 h⟩

namespace VirtualBundleTower

variable {d : ℤ} {T T' : VirtualBundleTower.{u} d}

def thomSpaceOfMap {m : ℕ} (φ : C(T.X m, T'.X m)) (hV : ∀ x, T'.V m (φ x) = T.V m x) :
    C(ThomSpace (T.V m), ThomSpace (T'.V m)) :=
  ⟨Quot.lift (fun a => Quot.mk _ (Sum.map (fun q : ThomSpace.disc (T.V m) =>
      (⟨(φ q.1.1, q.1.2), by
        show T'.V m (φ q.1.1) *ᵥ q.1.2 = q.1.2 ∧ ‖q.1.2‖ ≤ 1
        rw [hV]; exact q.2⟩ : ThomSpace.disc (T'.V m))) id a)) (by
      rintro _ _ ⟨q, rfl, rfl, hq⟩; exact Quot.sound ⟨_, rfl, rfl, hq⟩),
    continuous_quot_lift _ (continuous_quot_mk.comp (Continuous.sumMap
      (Continuous.subtype_mk
        ((φ.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)) _) continuous_id))⟩

def thomSpectrumOfMap (φ : ∀ m, C(T.X m, T'.X m)) (hV : ∀ m x, T'.V m (φ m x) = T.V m x)
    (hf : ∀ m x, T'.f m (φ m x) = φ (m + 1) (T.f m x)) : T.thomSpectrum ⟶ T'.thomSpectrum :=
  ⟨fun m => thomSpaceOfMap (φ m) (hV m), fun _ => rfl, fun m s e => by
    induction e using Quot.ind with
    | mk a =>
      rcases a with q | _
      · exact congrArg (Quot.mk _) (congrArg Sum.inl (Subtype.ext
          (Prod.ext (hf m q.1.1).symm rfl)))
      · rfl⟩

end VirtualBundleTower

namespace StableSymmetrySystem.GrassmannModel

variable (M : S.GrassmannModel.{u}) (n : ℕ)

def iterG {q : ℕ} (h : n ≤ q) : C(M.E n, M.E q) :=
  Nat.leRec (motive := fun q _ => C(M.E n, M.E q)) (ContinuousMap.id _)
    (fun k _ φ => (M.g k).comp φ) h

theorem iterG_succ {q : ℕ} (h : n ≤ q) :
    M.iterG n (h.trans q.le_succ) = (M.g q).comp (M.iterG n h) :=
  Nat.leRec_succ _ _ h

theorem iterG_smul {q : ℕ} (h : n ≤ q) (x : S.H n) (e : M.E n) :
    M.iterG n h (x • e) = S.iterI n q x • M.iterG n h e := by
  induction q, h using Nat.le_induction with
  | base =>
    rw [show M.iterG n (le_refl n) = ContinuousMap.id _ from Nat.leRec_self _ _, S.iterI_self]
    rfl
  | succ q hq ih =>
    rw [M.iterG_succ n hq, S.iterI_succ hq, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
      ih, M.g_smul, MonoidHom.comp_apply]

def unstableStab {q : ℕ} (h : n ≤ q) :
    C(StiefelBorel (Fin q ⊕ Fin q) ((S.ρ q).comp (S.iterI n q)) (M.E n),
      StiefelBorel (Fin (q + 1) ⊕ Fin (q + 1)) ((S.ρ (q + 1)).comp (S.iterI n (q + 1)))
        (M.E n)) :=
  ⟨Quot.lift (fun a => Quot.mk _ (⟨stiefelStab a.1.1, stiefelStab_mem_stiefel a.1.2⟩, a.2)) (by
      rintro ⟨⟨A, hA⟩, e⟩ ⟨⟨B, hB⟩, e'⟩ ⟨x, hAB, he⟩
      have hAB : A = B * (S.ρ q (S.iterI n q x) : Matrix _ _ ℝ) := hAB
      refine Quot.sound ⟨x, ?_, he⟩
      change stiefelStab A = stiefelStab B * (S.ρ (q + 1) (S.iterI n (q + 1) x) : Matrix _ _ ℝ)
      rw [S.iterI_succ h, MonoidHom.comp_apply, S.ρ_i, hAB]
      exact stiefelStab_mul_stabilize B _),
    continuous_quot_lift _ (continuous_quot_mk.comp
      (((continuous_stiefelStab.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
        _).prodMk continuous_snd))⟩

def toModel {q : ℕ} (h : n ≤ q) :
    C(StiefelBorel (Fin q ⊕ Fin q) ((S.ρ q).comp (S.iterI n q)) (M.E n),
      StiefelBorel (Fin q ⊕ Fin q) (S.ρ q) (M.E q)) :=
  ⟨Quot.lift (fun a => Quot.mk _ (a.1, M.iterG n h a.2)) (by
      rintro ⟨A, e⟩ ⟨B, e'⟩ ⟨x, hAB, he⟩
      exact Quot.sound ⟨S.iterI n q x, hAB, by
        change S.iterI n q x • M.iterG n h e = M.iterG n h e'
        rw [← M.iterG_smul n h, he]⟩),
    continuous_quot_lift _ (continuous_quot_mk.comp
      (continuous_fst.prodMk ((M.iterG n h).continuous.comp continuous_snd)))⟩

def unstableTower : VirtualBundleTower.{u} 0 where
  X q := {_x : StiefelBorel (Fin q ⊕ Fin q) ((S.ρ q).comp (S.iterI n q)) (M.E n) // n ≤ q}
  V q := (StiefelBorel.proj _ _ _).comp ⟨Subtype.val, continuous_subtype_val⟩
  mem q x := by
    obtain ⟨x, -⟩ := x
    induction x using Quot.ind with
    | mk a =>
      obtain ⟨⟨A, hA⟩, e⟩ := a
      have hA : Aᵀ * A = 1 := hA
      refine ⟨show (A * Aᵀ)ᵀ = A * Aᵀ by rw [transpose_mul, transpose_transpose],
        show A * Aᵀ * (A * Aᵀ) = A * Aᵀ by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA, Matrix.one_mul], ?_⟩
      show (A * Aᵀ).trace = _
      rw [trace_mul_comm, hA, trace_one, Fintype.card_fin]
      simp only [add_zero, Int.cast_natCast]
  f q := ContinuousMap.ofProp fun h =>
    ⟨fun x => ⟨M.unstableStab n h x, h.trans q.le_succ⟩,
      (M.unstableStab n h).continuous.subtype_mk _⟩
  compat q x v s t := by
    obtain ⟨x, -⟩ := x
    induction x using Quot.ind with
    | mk a =>
      obtain ⟨⟨A, hA⟩, e⟩ := a
      change (stiefelStab A * (stiefelStab A)ᵀ) *ᵥ snocSum v s t = snocSum ((A * Aᵀ) *ᵥ v) s 0
      rw [← mulVec_mulVec, transpose_stiefelStab_mulVec, stiefelStab_mulVec_snoc, mulVec_mulVec]

def unstableMadsenTillmann : Prespectrum.{u} := (M.unstableTower n).neg.thomSpectrum

def stabilization : M.unstableMadsenTillmann n ⟶ M.madsenTillmann :=
  VirtualBundleTower.thomSpectrumOfMap (T := (M.unstableTower n).neg) (T' := M.toTower.neg)
    (fun q => ContinuousMap.ofProp fun h => M.toModel n h)
    (fun q x => by
      obtain ⟨x, hx⟩ := x
      induction x using Quot.ind with
      | mk a => rfl)
    (fun q x => by
      obtain ⟨x, hx⟩ := x
      induction x using Quot.ind with
      | mk a =>
        show Quot.mk _ (_, M.g q (M.iterG n hx a.2)) = Quot.mk _ (_, M.iterG n _ a.2)
        rw [M.iterG_succ n hx]
        rfl)

end StableSymmetrySystem.GrassmannModel

end Stabilization

namespace StableSymmetrySystem.GrassmannModel

variable (M : S.GrassmannModel.{u}) (n : ℕ)

def IsStableTheory {E : Prespectrum.{u}} (F : M.unstableMadsenTillmann n ⟶ E) : Prop :=
  ∃ G : stableEquivalence.Q.obj M.madsenTillmann ⟶ stableEquivalence.Q.obj E,
    stableEquivalence.Q.map F = stableEquivalence.Q.map (M.stabilization n) ≫ G

end StableSymmetrySystem.GrassmannModel

namespace AddMonoidHom

variable {G : Type*} [AddCommGroup G] (χ : G →+ Additive ℂˣ)

def expPullback : AddSubgroup (G × ℂ) where
  carrier := {p | Complex.exp p.2 = ((Additive.toMul (χ p.1) : ℂˣ) : ℂ)}
  add_mem' {p q} hp hq := by
    simp_all only [Set.mem_ofPred_eq, Prod.snd_add, Complex.exp_add, Prod.fst_add, map_add,
      toMul_add, Units.val_mul]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Prod.snd_zero, Complex.exp_zero, Prod.fst_zero, map_zero,
      toMul_zero, Units.val_one]
  neg_mem' {p} hp := by
    simp_all only [Set.mem_ofPred_eq, Prod.snd_neg, Complex.exp_neg, Prod.fst_neg, map_neg,
      toMul_neg, Units.val_inv_eq_inv_val]

def expExtension : AddGroupExtension Complex.tateTwist χ.expPullback G where
  inl :=
    { toFun := fun w => ⟨(0, w), by
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 w.2
        simp only [expPullback, ← hk, zsmul_eq_mul, AddSubgroup.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Complex.exp_int_mul_two_pi_mul_I, map_zero,
          toMul_zero, Units.val_one]⟩
      map_zero' := rfl
      map_add' _ _ := Subtype.ext (Prod.ext (add_zero 0).symm rfl) }
  rightHom := (AddMonoidHom.fst G ℂ).comp χ.expPullback.subtype
  inl_injective _ _ h := Subtype.ext (congrArg (fun p : χ.expPullback => (p : G × ℂ).2) h)
  range_inl_eq_ker_rightHom := by
    ext ⟨⟨g, z⟩, hz⟩
    simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    refine ⟨fun ⟨w, hw⟩ => by rw [← hw]; rfl, fun hg => ?_⟩
    obtain rfl : g = 0 := hg
    have h := hz; change Complex.exp z = _ at h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1
      (by simpa only [map_zero, toMul_zero, Units.val_one] using h)
    exact ⟨⟨z, AddSubgroup.mem_zmultiples_iff.2 ⟨k, by rw [hk, zsmul_eq_mul]⟩⟩, rfl⟩
  rightHom_surjective g := ⟨⟨(g, Complex.log (Additive.toMul (χ g) : ℂˣ)),
    Complex.exp_log (Units.ne_zero _)⟩, rfl⟩

end AddMonoidHom

namespace PrincipalBundle

variable {M : Type*} [TopologicalSpace M] (P : PrincipalBundle.{u} ℂˣ M)

def LiftHomotopic (s s' : C(Circle, P.E)) : Prop :=
  ∃ H : C(I × Circle, P.E), (∀ z, H (0, z) = s z) ∧ (∀ z, H (1, z) = s' z) ∧
    ∀ t z, P.proj (H (t, z)) = P.proj (s z)

abbrev TateTorsorBundle : Type u := Quot P.LiftHomotopic

def TateTorsorBundle.proj : P.TateTorsorBundle → C(Circle, M) :=
  have hp : Continuous P.proj := continuous_iff_continuousAt.2 fun p => by
    obtain ⟨e, he, -⟩ := P.exists_trivialization (P.proj p)
    exact e.continuousOn_proj.continuousAt (e.open_source.mem_nhds (e.mem_source.2 he))
  Quot.lift (fun s => ⟨P.proj ∘ s, hp.comp s.continuous⟩) fun s s' ⟨H, _, h1, hH⟩ =>
    ContinuousMap.ext fun z => by
      simp only [ContinuousMap.coe_mk, Function.comp_apply]
      rw [← h1 z, hH]

instance TateTorsorBundle.instAddAction : AddAction ℤ P.TateTorsorBundle :=
  have hu : Continuous Circle.toUnits := Units.continuous_iff.2 ⟨continuous_subtype_val,
    (continuous_subtype_val.comp (continuous_inv (G := Circle))).congr fun z =>
      (Units.val_inv_eq_inv_val (Circle.toUnits z)).symm⟩
  let g : ℤ → C(Circle, ℂˣᵐᵒᵖ) := fun k => ⟨fun z => op (Circle.toUnits (z ^ k)),
    continuous_op.comp (hu.comp (continuous_zpow k))⟩
  let act : ℤ → C(Circle, P.E) → C(Circle, P.E) := fun k s =>
    ⟨fun z => g k z • s z, continuous_smul.comp ((g k).continuous.prodMk s.continuous)⟩
  { vadd := fun k => Quot.map (act k) fun s s' ⟨H, h0, h1, hH⟩ =>
      ⟨⟨fun p => g k p.2 • H p, continuous_smul.comp
        (((g k).continuous.comp continuous_snd).prodMk H.continuous)⟩,
        fun z => by simp only [ContinuousMap.coe_mk, h0, act],
        fun z => by simp only [ContinuousMap.coe_mk, h1, act],
        fun t z => by simp only [ContinuousMap.coe_mk, P.proj_smul, hH, act]⟩
    zero_vadd := Quot.ind fun s => congrArg (Quot.mk _) (ContinuousMap.ext fun z => by
      simp only [Circle.toUnits_apply, Circle.coe_zpow, ContinuousMap.coe_mk, zpow_ofNat,
        pow_zero, Units.mk0_one, op_one, one_smul, act, g])
    add_vadd := fun k l => Quot.ind fun s => congrArg (Quot.mk _) (ContinuousMap.ext fun z => by
      simp only [act, g, ContinuousMap.coe_mk, zpow_add, map_mul, op_mul, ← mul_smul, mul_comm]) }

end PrincipalBundle
