/-
Tests of the extended Calabi–Yau category of an open TCFT.
-/
import Canon.ChainFactorization.TCFT.AssociatedCalabiYau
import Canon.ChainFactorization.CalabiYau.Extended.Sanity
import Canon.ChainFactorization.TCFT.QuasiEquivalence.Sanity
import Canon.Lemmas.ChainFactorization.ClosedSector.GradedHomology
import Canon.Lemmas.ChainFactorization.ConstantTheory

/-!
# Tests of the extended Calabi–Yau category of an open TCFT

The empty sequence and single intervals go to the values at the empty boundary type and at single
intervals; a ternary operation is minus the action of its disc, a binary one the action itself;
quasi-isomorphisms go to quasi-isomorphisms and the zero map to none.  The constant theory gives
the category that is the ground field everywhere, with product, unit, pairing and copairing one.
Every extended category is given back by the theory built on its operations; the inverse of the
quasi-equivalence is quasi-isomorphic to this construction and keeps the homology of open states.
-/

noncomputable section

namespace ChainFactorization.AssociatedCalabiYauSanity

universe u

open CategoryTheory
open TheoryCalabiYau
open scoped TensorProduct

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The open boundary type with one interval from `a` to `b`. -/
def oneInterval (a b : L) : Open K d L := ⟨⟨⟨0, 1, fun _ => a, fun _ => b⟩⟩, rfl⟩

/-- The object of one interval is that interval. -/
theorem openObject_singleton (a b : L) :
    (openObject [(a, b)] : Open K d L) = oneInterval a b := by
  have h : openBoundary [(a, b)] = ⟨0, 1, fun _ => a, fun _ => b⟩ := by
    simp [openBoundary]
  exact ObjectProperty.FullSubcategory.ext (congrArg OpenClosed.mk h)

/-- The object of no interval is the empty one. -/
theorem openObject_nil : (openObject [] : Open K d L) = emptyOpen K d L := by
  have h : openBoundary ([] : List (L × L)) = ⟨0, 0, Fin.elim0, Fin.elim0⟩ := by
    simp only [openBoundary, List.length_nil, OpenClosedBoundary.mk.injEq, heq_eq_eq, true_and]
    exact ⟨funext fun i => i.elim0, funext fun i => i.elim0⟩
  exact ObjectProperty.FullSubcategory.ext (congrArg OpenClosed.mk h)

/-- The complex at one interval is the value of the theory at that interval. -/
theorem obj_singleton (Φ : OpenTCFT K d L) (a b : L) :
    ((openTCFTToCalabiYau K d L).obj Φ).obj [(a, b)] = Φ.obj.obj (oneInterval a b) :=
  congrArg Φ.obj.obj (openObject_singleton a b)

/-- The complex at the empty sequence is the value at the empty boundary type. -/
theorem obj_nil (Φ : OpenTCFT K d L) :
    ((openTCFTToCalabiYau K d L).obj Φ).obj [] = Φ.obj.obj (emptyOpen K d L) :=
  congrArg Φ.obj.obj openObject_nil

/-- The binary operation is the action of its disc, the ternary one minus it. -/
theorem act_mult (Φ : OpenTCFT K d L) (a b c e : L) (α : List (L × L)) :
    ((openTCFTToCalabiYau K d L).obj Φ).act (.mult [a, b, c] (by simp)) α =
        Φ.obj.act (discHom (.mult [a, b, c] (by simp)) α) ∧
      ((openTCFTToCalabiYau K d L).obj Φ).act (.mult [a, b, c, e] (by simp)) α =
        -Φ.obj.act (discHom (.mult [a, b, c, e] (by simp)) α) := by
  constructor <;> refine LinearMap.ext fun x => ?_ <;>
    simp [openTCFTToCalabiYau, extendedCategory, discMap, Disc.weight, Int.negOnePow_def]

/-- Quasi-isomorphisms go to quasi-isomorphisms. -/
theorem quasiIso_map {Φ Ψ : OpenTCFT K d L} {φ : Φ ⟶ Ψ} (h : theoryQuasiIso K (Open K d L) φ) :
    UnitalExtendedCalabiYau.quasiIso ((openTCFTToCalabiYau K d L).map φ) :=
  fun α => h (openObject α)

/-- The count of a disc beside intervals. -/
theorem count_discHom (g : Disc L) (α : List (L × L)) :
    pointChainCount K _ _ (discHom g α : openObject (α ++ g.source) ⟶ (_ : Open K 0 L)).hom =
      if g.deg 0 = 0 then 1 else 0 := by
  show pointChainCount K _ _ (chainClass K 0 (g.cellBeside α)) = _
  rw [pointChainCount_chainClass (g.isNodal_cellBeside α), pointWeight, g.degree_cellBeside]

/-- In the constant theory a disc multiplies by the factor of the ground category. -/
theorem act_constant (g : Disc L) (α : List (L × L)) (x : K) :
    ((openTCFTToCalabiYau K 0 L).obj (constantOpenTheory K L)).act g α x =
      (x * ExtendedSanity.factor L K g : K) := by
  show (g.weight : K) • (pointChainCount K _ _ (discHom g α : openObject (α ++ g.source) ⟶
      (_ : Open K 0 L)).hom • x) = _
  rw [count_discHom]
  cases g with
  | mult M h =>
    by_cases hM : M.length = 3
    · simp [ExtendedSanity.factor, Disc.deg, Disc.weight, hM, Int.negOnePow_def]
    · have : (M.length : ℤ) - 3 ≠ 0 := by omega
      simp [ExtendedSanity.factor, Disc.deg, hM, this]
  | _ => simp [ExtendedSanity.factor, Disc.deg, Disc.weight]

/-- In the constant theory the pairing and copairing are one. -/
theorem pairing_constant (a b : L) (α : List (L × L)) (x : K) :
    ((openTCFTToCalabiYau K 0 L).obj (constantOpenTheory K L)).act (.pairing a b) α x = x ∧
      ((openTCFTToCalabiYau K 0 L).obj (constantOpenTheory K L)).act (.copairing a b) α x = x :=
  ⟨(act_constant _ α x).trans (mul_one x), (act_constant _ α x).trans (mul_one x)⟩

/-- In the constant theory the units are one. -/
theorem unit_constant (a : L) (α : List (L × L)) (x : K) :
    ((openTCFTToCalabiYau K 0 L).obj (constantOpenTheory K L)).act (.unit a) α x = x :=
  (act_constant _ α x).trans (mul_one x)

/-- The constant theory goes to the category that is the ground field everywhere. -/
theorem map_constant :
    Nonempty ((openTCFTToCalabiYau K 0 L).obj (constantOpenTheory K L) ≅
      ExtendedSanity.ground L K) := by
  have perm_eq : ∀ {α β : List (L × L)} (σ : IntervalPerm α β) (x : K),
      ((openTCFTToCalabiYau K 0 L).obj (constantOpenTheory K L)).perm σ x = x := fun σ x => by
    show pointChainCount K _ _ (surfaceRelabel K 0 σ.boundaryIso) • x = x
    rw [relabel_count, one_smul]
  have comparison_eq : ∀ (α β : List (L × L)) (x y : K),
      ((openTCFTToCalabiYau K 0 L).obj (constantOpenTheory K L)).comparison α β
        (show _ from x ⊗ₜ[K] y) = (x * y : K) := fun α β x y => by
    show pointChainCount K _ _ (surfaceRelabel K 0 (appendIso α β)) • (x * y) = x * y
    rw [relabel_count, one_smul]
  have mem_iff : ∀ {p : ℤ} {x : K}, x ∈ constantDeg K p ↔
      x ∈ (if p = 0 then (⊤ : Submodule K K) else ⊥) := Iff.rfl
  exact ⟨
    { hom :=
        { app := fun _ => LinearMap.id
          app_mem := fun h => mem_iff.1 h
          d_app := fun _ => rfl
          app_perm := fun σ x => perm_eq σ x
          app_comparison := fun x y => comparison_eq _ _ x y
          app_act := fun g α x => act_constant (K := K) g α x }
      inv :=
        { app := fun _ => LinearMap.id
          app_mem := fun h => mem_iff.2 h
          d_app := fun _ => rfl
          app_perm := fun σ x => (perm_eq σ x).symm
          app_comparison := fun x y => (comparison_eq _ _ x y).symm
          app_act := fun g α x => (act_constant (K := K) g α x).symm }
      hom_inv_id := rfl
      inv_hom_id := rfl }⟩

/-- The open theory `Φ` has the ground field in degree zero at every boundary type, with its product
as comparison maps; a cell of dimension zero acts as the identity and any other cell as zero. -/
def CountsPoints (Φ : OpenTCFT K 0 L) : Prop :=
  ∃ e : ∀ a : Open K 0 L, Φ.obj.obj a ≃ₗ[K] K,
    (∀ a n x, x ∈ Φ.obj.deg a n ↔ n = 0 ∨ x = 0) ∧
    (∀ a b x y, e _ (Φ.obj.μ a b (x ⊗ₜ y)) = e a x * e b y) ∧
    ∀ (a b : Open K 0 L) (φ : a ⟶ b) (l : CellList a.obj.boundary b.obj.boundary),
      l.IsNodal → φ.hom = chainClass K 0 l →
        ∀ x, e b (Φ.obj.act φ x) = if l.degree 0 = 0 then e a x else 0

/-- The constant theory in words: an open theory that counts points goes to the category that is the
ground field everywhere. -/
theorem exists_countsPoints : ∃ Φ : OpenTCFT K 0 L, CountsPoints Φ ∧
    Nonempty ((openTCFTToCalabiYau K 0 L).obj Φ ≅ ExtendedSanity.ground L K) := by
  refine ⟨constantOpenTheory K L, ⟨fun _ => LinearEquiv.refl K K,
    fun a n x => mem_constantDeg (K := K), fun a b x y => rfl, fun a b φ l hl hφ x => ?_⟩,
    map_constant⟩
  show pointChainCount K a.obj.boundary b.obj.boundary φ.hom • (x : K) = _
  rw [hφ, pointChainCount_chainClass hl, pointWeight]
  split_ifs
  exacts [one_smul K (x : K), zero_smul K (x : K)]

/-- An extended category is recovered from the theory built on it: operations of every arity,
units, pairing, copairing and comparison maps, with their signs. -/
theorem gives_back (C : UnitalExtendedCalabiYau.{u, u, u} K L d) :
    ∃ f : (openTCFTToCalabiYau K d L).obj ((calabiYauToOpenTCFT K d L).obj C) ⟶ C,
      UnitalExtendedCalabiYau.quasiIso f :=
  ⟨(categoryRoundTrip K d L).app C, quasiIso_categoryRoundTrip C⟩

/-- The theory built on a category from its operations inverts the functor up to quasi-isomorphisms,
so the inverse of the quasi-equivalence, and any other, is quasi-isomorphic to that construction. -/
theorem inverse_unique :
    AreHomotopyInverse (theoryQuasiIso K (Open K d L)) UnitalExtendedCalabiYau.quasiIso
        (openTCFTToCalabiYau K d L) (calabiYauToOpenTCFT K d L) ∧
      ∀ G : UnitalExtendedCalabiYau.{u, u, u} K L d ⥤ OpenTCFT K d L,
        AreHomotopyInverse (theoryQuasiIso K (Open K d L)) UnitalExtendedCalabiYau.quasiIso
          (openTCFTToCalabiYau K d L) G →
        Functor.QuasiIsomorphic UnitalExtendedCalabiYau.quasiIso (theoryQuasiIso K (Open K d L))
          (openTCFTToCalabiYau K d L).inverse G :=
  ⟨areHomotopyInverse_extendedCategory K d L,
    fun _ hG => QuasiEquivalenceSanity.quasiIsomorphic_inverse _ hG⟩

/-- The open states of the theory that the inverse gives have the homology of the category. -/
theorem homology_inverse (C : UnitalExtendedCalabiYau.{u, u, u} K L d) (α : List (L × L)) (n : ℤ) :
    Nonempty (homology ((openTCFTToCalabiYau K d L).inverse.obj C).obj.toComplexFamily
      (openObject α) n ≅ homology C.toComplexFamily α n) := by
  have key : ∀ {P Q : UnitalExtendedCalabiYau.{u, u, u} K L d ⥤ UnitalExtendedCalabiYau.{u, u, u} K L d},
      Functor.QuasiIsomorphic UnitalExtendedCalabiYau.quasiIso UnitalExtendedCalabiYau.quasiIso P Q →
      ∀ H, ClosedSector.HasHomology (P.obj C).toComplexFamily α H ↔
        ClosedSector.HasHomology (Q.obj C).toComplexFamily α H := by
    intro P Q h
    induction h with
    | rel P Q h =>
      obtain ⟨-, -, φ, hφ⟩ := h
      exact fun H => ⟨fun h => h.map (fun hx => (φ.app C).app_mem hx) (hφ C α),
        fun h => h.comap (fun hx => (φ.app C).app_mem hx) (hφ C α)⟩
    | refl P => exact fun _ => Iff.rfl
    | symm P Q _ ih => exact fun H => (ih H).symm
    | trans P Q S _ _ ih₁ ih₂ => exact fun H => (ih₁ H).trans (ih₂ H)
  exact ((key (openTCFTToCalabiYau K d L).areHomotopyInverse.2.2.1 _).2
    (ClosedSector.hasHomology_homology C.toComplexFamily α)).nonempty_homology_iso n

/-- The zero endomorphism of the constant theory. -/
def constantZero : constantOpenTheory K L ⟶ constantOpenTheory K L :=
  ObjectProperty.homMk
    { app := fun _ => 0
      app_mem := fun _ => zero_mem _
      d_app := fun _ => by simp
      app_act := fun _ _ => by simp
      app_μ := fun _ _ => by simp }

/-- It does not go to a quasi-isomorphism: the functor does not forget the maps. -/
theorem not_quasiIso_map_zero :
    ¬ UnitalExtendedCalabiYau.quasiIso
      ((openTCFTToCalabiYau K 0 L).map (constantZero (K := K) (L := L))) := fun h => by
  obtain ⟨y, hy⟩ := (h []).2.1 (show K from 1) rfl ⟨0, rfl⟩
  exact one_ne_zero (α := K) (hy.symm.trans rfl)

end ChainFactorization.AssociatedCalabiYauSanity

end
