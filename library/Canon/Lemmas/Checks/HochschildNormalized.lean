/-
The degenerate chains of the Hochschild complex, and the normalised complex.
-/
import Canon.Lemmas.Blob.HochschildLoop
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.AlgebraicTopology.DoldKan.Decomposition
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence

/-!
# The normalised Hochschild complex

The Hochschild chains of a linear category form a simplicial module, the linearised loops.  By the
Dold-Kan machinery its degenerate chains, spanned by the chains with an identity among the entries
after the first, can be divided out without changing the homology.

## Main results

* `Checks.HochschildNormalized.degenerateChains`: the degenerate chains.
* `Checks.HochschildNormalized.exists_normalized`: the quotient of the Hochschild complex by the
  degenerate chains is quasi-isomorphic to it.
-/

open CategoryTheory CategoryTheory.Hochschild Blob Blob.CyclicBar
open AlgebraicTopology AlgebraicTopology.DoldKan Opposite Simplicial
open scoped TensorProduct DirectSum

universe u v w

noncomputable section

namespace Checks.HochschildNormalized

section Chains

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The degenerate chains: the span of the chains `x ⊗ a₁ ⊗ ⋯ ⊗ aₘ` with an identity among
`a₁, …, aₘ`. -/
def degenerateChains (M : C ⥤ Cᵒᵖ ⥤ ModuleCat k) (m : ℕ) : Submodule k (CoeffChains k M m) :=
  Submodule.span k {z | ∃ (c : Fin (m + 1) → C) (x : (M.obj (c 0)).obj (op (c (0 + 1))))
    (a : ∀ i : Fin m, c (i.succ + 1) ⟶ c i.succ),
    (∃ (i : Fin m) (e : c (i.succ + 1) = c i.succ), a i = eqToHom e) ∧ coeff k M c x a = z}

end Chains

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

/-- The linearised loops as a simplicial module. -/
def simplicialBar : SimplicialObject (ModuleCat.{max u v w} k) where
  obj Δ := ModuleCat.of k (Bar k C Δ.unop.len)
  map f := ModuleCat.ofHom (pullLin k (Loop.conjRev f.unop.toOrderHom))
  map_id Δ := ModuleCat.hom_ext (LinearMap.ext_on_range (span_range_ι k _) fun x => by
    show pullLin k (Loop.conjRev _) (ι k x) = ι k x
    rw [pullLin_ι]
    exact congrArg (ι k) (Loop.act_id x))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext_on_range (span_range_ι k _) fun x => by
    show pullLin k (Loop.conjRev _) (ι k x) =
      pullLin k (Loop.conjRev _) (pullLin k (Loop.conjRev _) (ι k x))
    rw [pullLin_ι, pullLin_ι, pullLin_ι]
    exact congrArg (ι k) (Loop.act_act f.unop g.unop x).symm)

variable {C}

/-- Hochschild chains are recovered from their linearised loops. -/
theorem toHochschild_ofHochschild {n : ℕ} (z : Hochschild.Chains k C n) :
    toHochschild k (ofHochschild k z) = z := by
  obtain ⟨w, rfl⟩ := (toHochschild_bijective k).2 z
  rw [ofHochschild_toHochschild]

/-- The linearised loops as Hochschild chains with coefficients in `C`. -/
def toCoeffChains (n : ℕ) : Bar k C n ≃ₗ[k] Hochschild.CoeffChains k (linearYoneda k C) n :=
  LinearEquiv.ofBijective (Hochschild.selfCoeff k n ∘ₗ toHochschild k)
    ((Hochschild.selfCoeff_bijective k).comp (toHochschild_bijective k))

/-- The identification carries the alternating sum of the faces to the differential. -/
theorem coeffDifferential_toCoeffChains (n : ℕ) (z : Bar k C (n + 1)) :
    Hochschild.coeffDifferential k (linearYoneda k C) n (toCoeffChains k (n + 1) z) =
      toCoeffChains k n (StrictChains.faceSum (faceData k C) n z) :=
  (Hochschild.coeffDifferential_selfCoeff k _).trans
    (congrArg (Hochschild.selfCoeff k n) (differential_toHochschild k z))

/-- The sum of the faces with integral signs. -/
theorem faceSum_apply (n : ℕ) (z : Bar k C (n + 1)) :
    StrictChains.faceSum (faceData k C) n z =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (faceData k C).d n i z := by
  rw [StrictChains.faceSum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply]
  rcases Nat.even_or_odd (i : ℕ) with h | h
  · rw [h.neg_one_pow, h.neg_one_pow, one_smul, one_smul]
  · rw [h.neg_one_pow, h.neg_one_pow, neg_one_smul, neg_one_smul]

/-- The alternating face complex of the linearised loops. -/
theorem alternatingFaceMapComplex_d (n : ℕ) :
    ((alternatingFaceMapComplex _).obj (simplicialBar k C)).d (n + 1) n =
      ModuleCat.ofHom (StrictChains.faceSum (faceData k C) n) := by
  rw [alternatingFaceMapComplex_obj_d]
  refine ModuleCat.hom_ext (LinearMap.ext fun z => Eq.trans ?_ (faceSum_apply k n z).symm)
  simp only [AlternatingFaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul]
  exact LinearMap.sum_apply _ _ z

/-- The Hochschild complex is the alternating face complex of the linearised loops. -/
def hochschildIso : (alternatingFaceMapComplex _).obj (simplicialBar k C) ≅
    Linear.hochschildComplex k C :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (toCoeffChains k n).toModuleIso)
    fun i j hij => by
      obtain rfl : j + 1 = i := hij
      rw [alternatingFaceMapComplex_d]
      have hd : (Linear.hochschildComplex k C).d (j + 1) j =
          ModuleCat.ofHom (Hochschild.coeffDifferential k (linearYoneda k C) j) :=
        (ChainComplex.of_d (fun m => ModuleCat.of k (Hochschild.CoeffChains k (linearYoneda k C) m))
          (fun m => ModuleCat.ofHom (Hochschild.coeffDifferential k (linearYoneda k C) m)) j :)
      rw [hd]
      exact ModuleCat.hom_ext (LinearMap.ext fun z => coeffDifferential_toCoeffChains k j z)

/-! ### Loops with an identity -/

omit [Preadditive C] [Linear k C] in
/-- A morphism with the word of an identity is an identity up to names of its ends. -/
theorem exists_eqToHom_of_mk_eq {X Y Z : C} {f : X ⟶ Y}
    (h : ArrowWord.mk f = ArrowWord.mk (𝟙 Z)) : ∃ e : X = Y, f = eqToHom e := by
  obtain ⟨rfl, rfl⟩ := ArrowWord.eq_of_mk_eq h
  exact ⟨rfl, ArrowWord.mk_injective h⟩

omit [Preadditive C] [Linear k C] in
/-- The word of an identity between two names of an object. -/
theorem mk_eqToHom {X Y : C} (e : X = Y) :
    ArrowWord.mk (eqToHom e) = ArrowWord.mk (𝟙 Y) := by
  subst e
  rfl

omit [Preadditive C] [Linear k C] in
/-- Moving the vertices of a loop back along identities does not change it. -/
theorem pull_eq_self {n : ℕ} (x : Loop C n) (ρ : Fin (n + 1) →o Fin (n + 1))
    (hρ : ∀ i, ρ i ≤ i)
    (H : ∀ i, ∃ e : x.chain.obj (ρ i) = x.chain.obj i, x.chain.map (homOfLE (hρ i)) = eqToHom e) :
    Loop.pull ρ x = x := by
  refine loop_ext (fun i => (H i).1) fun o => ?_
  cases o with
  | none =>
    obtain ⟨e, he⟩ := H (Fin.last n)
    show ArrowWord.mk (x.chain.map (homOfLE (Fin.le_last (ρ (Fin.last n)))) ≫ x.back ≫
      x.chain.map (homOfLE (Fin.zero_le (ρ 0)))) = ArrowWord.mk x.back
    rw [mk_map_of_eq x (homOfLE (Fin.zero_le (ρ 0))) (le_antisymm (hρ 0) (Fin.zero_le _))]
    erw [he]
    exact ArrowWord.mk_eqToHom_comp_comp _ _ _
  | some r =>
    obtain ⟨e, he⟩ := H r.castSucc
    obtain ⟨e', he'⟩ := H r.succ
    have hr : r.castSucc ≤ r.succ := Fin.castSucc_lt_succ.le
    show ArrowWord.mk (x.chain.map (homOfLE (ρ.monotone hr))) =
      ArrowWord.mk (x.chain.map (homOfLE hr))
    rw [← ArrowWord.mk_comp_eqToHom _ e', ← he', ← Functor.map_comp,
      ← ArrowWord.mk_eqToHom_comp e (x.chain.map (homOfLE hr)), ← he, ← Functor.map_comp]
    rfl

omit [Preadditive C] [Linear k C] in
/-- A loop with an identity is degenerate. -/
theorem eq_degeneracy {n : ℕ} (x : Loop C (n + 1)) (r : Fin (n + 1))
    (h : ∃ e : x.chain.obj r.castSucc = x.chain.obj r.succ,
      x.chain.map (homOfLE Fin.castSucc_lt_succ.le) = eqToHom e) :
    Loop.degeneracy r.rev (Loop.face r.rev.castSucc x) = x := by
  let ρ : Fin (n + 2) →o Fin (n + 2) := Loop.conjRev
    (SimplexCategory.σ r.rev ≫ SimplexCategory.δ r.rev.castSucc).toOrderHom
  have hv : ∀ j : Fin (n + 2), (ρ j : ℕ) = if (j : ℕ) = r + 1 then (r : ℕ) else j := fun j => by
    have := j.isLt; have := r.isLt
    show (((r.rev.castSucc.succAbove (r.rev.predAbove j.rev)).rev : Fin (n + 2)) : ℕ) = _
    simp only [Fin.val_rev, Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp at * <;> omega
  have hle : ∀ j, ρ j ≤ j := fun j => by
    have := hv j
    rw [Fin.le_def]
    split_ifs at this <;> omega
  refine (Loop.act_act _ _ x).trans (pull_eq_self x ρ hle fun j => ?_)
  by_cases hj : j = r.succ
  · subst hj
    have key : ∀ p (hp : p ≤ r.succ), p = r.castSucc →
        ∃ e : x.chain.obj p = x.chain.obj r.succ, x.chain.map (homOfLE hp) = eqToHom e := by
      rintro _ hp rfl
      exact h
    exact key _ _ (Fin.ext (by rw [hv, if_pos (by simp)]; simp))
  · have e : ρ j = j := Fin.ext (by
      rw [hv, if_neg fun h => hj (Fin.ext (by simpa using h))])
    exact ⟨congrArg _ e, mk_map_of_eq x _ e.symm⟩

/-- The chain of a degenerate loop has an identity among its entries after the first. -/
theorem toCoeffChains_degeneracy_mem {n : ℕ} (i : Fin (n + 1)) (y : Loop C n) :
    toCoeffChains k (n + 1) (ι k (Loop.degeneracy i y)) ∈
      degenerateChains k (linearYoneda k C) (n + 1) := by
  let x := Loop.degeneracy i y
  let θ : Fin (n + 2) →o Fin (n + 1) := Loop.conjRev (SimplexCategory.σ i).toOrderHom
  have hθ : θ i.rev.succ = θ i.rev.castSucc := by
    show ((i.predAbove i.rev.succ.rev).rev : Fin (n + 1)) = (i.predAbove i.rev.castSucc.rev).rev
    simp [Fin.rev_succ, Fin.rev_castSucc]
  have hi : slotIndex.symm i.succ = some i.rev := by
    rw [Equiv.symm_apply_eq]
    show i.succ = i.rev.rev.succ
    rw [Fin.rev_rev]
  have hw : ArrowWord.mk (loopEntry k x i.succ) =
      ArrowWord.mk (𝟙 (y.chain.obj (θ i.rev.succ))) := by
    rw [mk_loopEntry, hi]
    show ArrowWord.mk (y.chain.map (homOfLE (θ.monotone Fin.castSucc_lt_succ.le))) = _
    rw [mk_map_of_eq y _ hθ, mk_eqToHom]
  obtain ⟨e, he⟩ := exists_eqToHom_of_mk_eq hw
  refine Submodule.subset_span ⟨loopObj x, Hochschild.asBimodule k _ _ (loopEntry k x 0),
    fun j => loopEntry k x j.succ, ⟨i, e, he⟩, ?_⟩
  show _ = Hochschild.selfCoeff k (n + 1) (toHochschild k (ι k x))
  rw [toHochschild_ι, Hochschild.selfCoeff_of]

/-- A chain with an identity among its entries after the first is that of a degenerate loop. -/
theorem exists_toCoeffChains_degeneracy {n : ℕ} (c : Fin (n + 2) → C)
    (x : ((linearYoneda k C).obj (c 0)).obj (op (c (0 + 1))))
    (a : ∀ i : Fin (n + 1), c (i.succ + 1) ⟶ c i.succ) (i : Fin (n + 1))
    (h : ∃ e : c (i.succ + 1) = c i.succ, a i = eqToHom e) :
    ∃ (j : Fin (n + 1)) (y : Loop C n), toCoeffChains k (n + 1) (ι k (Loop.degeneracy j y)) =
      Hochschild.coeff k (linearYoneda k C) c x a := by
  let b : ∀ l : Fin (n + 2), c (l + 1) ⟶ c l :=
    Fin.cons ((Hochschild.asBimodule k _ _).symm x) a
  let y := tupleLoop k c b
  have hi : slotIndex (some i.rev) = i.succ := by
    show i.rev.rev.succ = i.succ
    rw [Fin.rev_rev]
  have hw : ArrowWord.mk (y.chain.map (homOfLE (Fin.castSucc_lt_succ (i := i.rev)).le)) =
      ArrowWord.mk (𝟙 (c i.succ)) := by
    obtain ⟨e, he⟩ := h
    refine (slotWord_ofLoop_tupleLoop k c b (some i.rev)).trans ?_
    rw [hi, ← mk_eqToHom e, ← he]
    rfl
  refine ⟨i.rev.rev, Loop.face i.rev.rev.castSucc y, ?_⟩
  rw [eq_degeneracy y i.rev (exists_eqToHom_of_mk_eq hw)]
  show Hochschild.selfCoeff k (n + 1) (toHochschild k (ι k (tupleLoop k c b))) = _
  rw [← ofHochschild_of, toHochschild_ofHochschild, Hochschild.selfCoeff_of]
  rfl

/-- The projection of the linearised loops onto the normalised ones. -/
def normalProjection (n : ℕ) : Bar k C n →ₗ[k] Bar k C n :=
  ((PInfty : AlternatingFaceMapComplex.obj (simplicialBar k C) ⟶ _).f n).hom

/-- In degree `0` the projection is the identity. -/
theorem normalProjection_zero (z : Bar k C 0) : normalProjection k 0 z = z :=
  rfl

/-- Degenerate loops have projection zero. -/
theorem normalProjection_degeneracy {n : ℕ} (j : Fin (n + 1)) (y : Loop C n) :
    normalProjection k (n + 1) (ι k (Loop.degeneracy j y)) = 0 := by
  refine (congrArg (normalProjection k (n + 1)) (pullLin_ι k _ y).symm).trans ?_
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (σ_comp_PInfty (simplicialBar k C) j))
    (ι k y)

/-- The value of a sum of maps of modules lies where the values of the maps do. -/
theorem sum_hom_mem {R : Type*} [Ring R] {A B : ModuleCat R} {ι : Type*} (s : Finset ι)
    (g : ι → (A ⟶ B)) (z : A) (S : Submodule R B) (h : ∀ i ∈ s, (g i).hom z ∈ S) :
    (∑ i ∈ s, g i).hom z ∈ S := by
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  exact Submodule.sum_mem _ h

/-- The degeneracies take values in the span of the degenerate loops. -/
theorem degeneracy_mem {n : ℕ} (j : Fin (n + 1)) (w : Bar k C n) :
    pullLin k (Loop.conjRev (SimplexCategory.σ j).toOrderHom) w ∈ Submodule.span k
      (Set.range fun p : Fin (n + 1) × Loop C n => ι k (Loop.degeneracy p.1 p.2)) := by
  have hw : w ∈ Submodule.span k (Set.range (ι k (C := C) (n := n))) := by
    rw [span_range_ι]
    trivial
  refine Submodule.span_induction (fun _ ⟨y, hy⟩ => ?_) ?_ (fun _ _ _ _ ha hb => ?_)
    (fun r _ _ ha => ?_) hw
  · rw [← hy, pullLin_ι]
    exact Submodule.subset_span ⟨(j, y), rfl⟩
  · rw [map_zero]
    exact zero_mem _
  · rw [map_add]
    exact add_mem ha hb
  · rw [map_smul]
    exact Submodule.smul_mem _ r ha

/-- A chain differs from its projection by degenerate loops. -/
theorem sub_normalProjection_mem {n : ℕ} (z : Bar k C (n + 1)) :
    z - normalProjection k (n + 1) z ∈ Submodule.span k
      (Set.range fun p : Fin (n + 1) × Loop C n => ι k (Loop.degeneracy p.1 p.2)) := by
  have h := decomposition_Q (X := simplicialBar k C) n (n + 1)
  have hz : z - normalProjection k (n + 1) z =
      ((Q (n + 1) : AlternatingFaceMapComplex.obj (simplicialBar k C) ⟶ _).f (n + 1)).hom z := by
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (P_add_Q_f (X := simplicialBar k C) (n + 1) (n + 1))) z
    exact sub_eq_of_eq_add' h1.symm
  rw [hz, h]
  refine sum_hom_mem (A := (simplicialBar k C) _⦋n + 1⦌) (B := (simplicialBar k C) _⦋n + 1⦌)
    _ _ z _ fun i _ => ?_
  exact degeneracy_mem k i.rev (((simplicialBar k C).δ i.rev.succ).hom
    (((P (i : ℕ) : AlternatingFaceMapComplex.obj (simplicialBar k C) ⟶ _).f (n + 1)).hom z))

/-- The projection kills exactly the degenerate chains. -/
theorem normalProjection_eq_zero_iff {n : ℕ} (z : Bar k C n) :
    normalProjection k n z = 0 ↔
      toCoeffChains k n z ∈ degenerateChains k (linearYoneda k C) n := by
  cases n with
  | zero =>
    have h : degenerateChains k (linearYoneda k C) 0 = ⊥ := by
      refine Submodule.span_eq_bot.2 ?_
      rintro _ ⟨c, x, a, ⟨i, -⟩, rfl⟩
      exact i.elim0
    rw [h, Submodule.mem_bot, normalProjection_zero, EmbeddingLike.map_eq_zero_iff]
  | succ n =>
    constructor
    · intro hz
      have hs := sub_normalProjection_mem k z
      rw [hz, sub_zero] at hs
      refine Submodule.span_induction (fun _ ⟨p, hp⟩ => ?_) ?_ (fun _ _ _ _ ha hb => ?_)
        (fun r _ _ ha => ?_) hs
      · rw [← hp]
        exact toCoeffChains_degeneracy_mem k p.1 p.2
      · rw [map_zero]
        exact zero_mem _
      · rw [map_add]
        exact add_mem ha hb
      · rw [map_smul]
        exact Submodule.smul_mem _ r ha
    · intro hz
      rw [← (toCoeffChains k (n + 1)).symm_apply_apply z]
      refine Submodule.span_induction (fun _ h => ?_) ?_ (fun _ _ _ _ ha hb => ?_)
        (fun r _ _ ha => ?_) hz
      · obtain ⟨c, x, a, ⟨i, h⟩, rfl⟩ := h
        obtain ⟨j, y, hy⟩ := exists_toCoeffChains_degeneracy k c x a i h
        rw [← hy, LinearEquiv.symm_apply_apply, normalProjection_degeneracy]
      · rw [map_zero, map_zero]
      · rw [map_add, map_add, ha, hb, add_zero]
      · rw [map_smul, map_smul, ha, smul_zero]

variable (C)

/-- **Normalisation**: the Hochschild complex has a quasi-isomorphic quotient by its degenerate
chains. -/
theorem exists_normalized : ∃ (N : ChainComplex (ModuleCat.{max u v w} k) ℕ)
    (π : Linear.hochschildComplex k C ⟶ N), QuasiIso π ∧ ∀ m, Function.Surjective (π.f m).hom ∧
      ∀ z : CoeffChains k (linearYoneda k C) m,
        (π.f m).hom z = 0 ↔ z ∈ degenerateChains k (linearYoneda k C) m := by
  let X := simplicialBar k C
  let q : (alternatingFaceMapComplex _).obj X ⟶ (normalizedMooreComplex _).obj X :=
    PInftyToNormalizedMooreComplex X
  let i : (normalizedMooreComplex _).obj X ⟶ (alternatingFaceMapComplex _).obj X :=
    inclusionOfMooreComplexMap X
  have hq : QuasiIso q :=
    (homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := X)).quasiIso_inv
  have hiq : i ≫ q = 𝟙 _ := (splitMonoInclusionOfMooreComplexMap X).id
  have hqi : q ≫ i = PInfty :=
    PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap X
  have hπ : ∀ m (z : CoeffChains k (linearYoneda k C) m),
      (((hochschildIso k).inv ≫ q).f m).hom z = (q.f m).hom ((toCoeffChains k m).symm z) :=
    fun m z => rfl
  have hi : ∀ m w, (q.f m).hom ((i.f m).hom w) = w := fun m w =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom hiq m)) w
  have hP : ∀ m (y : Bar k C m), (i.f m).hom ((q.f m).hom y) = normalProjection k m y := fun m y =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom hqi m)) y
  refine ⟨(normalizedMooreComplex _).obj X, (hochschildIso k).inv ≫ q, inferInstance,
    fun m => ⟨fun w => ⟨toCoeffChains k m ((i.f m).hom w), ?_⟩, fun z => ?_⟩⟩
  · exact (hπ m _).trans ((congrArg (q.f m).hom ((toCoeffChains k m).symm_apply_apply _)).trans
      (hi m w))
  · have h := normalProjection_eq_zero_iff k ((toCoeffChains k m).symm z)
    rw [LinearEquiv.apply_symm_apply, ← hP] at h
    rw [hπ, ← h]
    refine ⟨fun hz => (congrArg (i.f m).hom hz).trans (map_zero _), fun hz => ?_⟩
    exact (hi m _).symm.trans ((congrArg (q.f m).hom hz).trans (map_zero _))

end Checks.HochschildNormalized
