import Canon.FiniteTypeFoundations.SymplecticJacobi.Product
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.ContractStages
import Canon.Lemmas.Jacobi.GaussianParts.PairWeights
import Canon.Lemmas.Jacobi.GaussianParts.SumGlue

/-!
# The product of symplectic Jacobi diagrams is associative

Both bracketings of a product of three diagrams are the sum over all ways of gluing legs of an
earlier factor to legs of a later one, so the commutator satisfies the Jacobi identity.

## Main definitions and results

* `SymplecticJacobi.Space.glueWeighted`: all gluings with weights for unordered pairs.
* `SymplecticJacobi.Space.star_assoc`, `SymplecticJacobi.Space.bracket_jacobi`.
-/

noncomputable section

namespace FiniteTypeFoundations

namespace SymplecticJacobi

open Jacobi Jacobi.GaussianParts

namespace Space

variable {H : Type} [AddCommGroup H] [Module ℚ H] (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ)
variable {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]

/-- The weight of an unordered pair of points: both orders counted. -/
def pairFormWeight (k : L → L → ℚ) (c : L → H) : Sym2 L → ℚ :=
  Sym2.lift ⟨fun a b => k a b * ω (c a) (c b) + k b a * ω (c b) (c a), fun _ _ => add_comm _ _⟩

/-- The weighted sum over all gluings of points in unordered pairs. -/
def glueWeighted (k : L → L → ℚ) (c : L → H) : Jacobi.Space ℚ L →ₗ[ℚ] Space H :=
  ∑ m : LegPairs L, GaussianParts.pairWeight (pairFormWeight ω k c) m.1 •
    (ofSpace fun l : {l : L // m.1 l = l} => c l.1).comp (Jacobi.Space.contract ℚ 0 m.1 m.2)

omit [Fintype M] [DecidableEq M] in
/-- The sum of gluings, written out. -/
theorem glueWeighted_apply (k : L → L → ℚ) (c : L → H) (x : Jacobi.Space ℚ L) :
    glueWeighted ω k c x = ∑ m : LegPairs L, GaussianParts.pairWeight (pairFormWeight ω k c) m.1 •
      ofSpace (fun l : {l : L // m.1 l = l} => c l.1) (Jacobi.Space.contract ℚ 0 m.1 m.2 x) := by
  simp [glueWeighted]

omit [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M] in
/-- The weight pulled back along a map of the points. -/
theorem pairFormWeight_map (k : M → M → ℚ) (c : M → H) (f : L → M) :
    (fun z => pairFormWeight ω k c (z.map f)) = pairFormWeight ω (fun a b => k (f a) (f b)) (c ∘ f) := by
  funext z
  induction z using Sym2.ind with
  | _ a b => rfl

/-- The sum of gluings does not depend on the names of the points. -/
theorem glueWeighted_relabelLegs (k : M → M → ℚ) (c : M → H) (e : L ≃ M) (x : Jacobi.Space ℚ L) :
    glueWeighted ω k c (Jacobi.Space.relabelLegs ℚ e x) =
      glueWeighted ω (fun a b => k (e a) (e b)) (c ∘ e) x := by
  simp only [glueWeighted, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  let E : LegPairs L ≃ LegPairs M := (e.arrowCongr e).subtypeEquiv fun m =>
    ⟨fun h l => by simp [h], fun h l => by simpa using h (e l)⟩
  refine (Fintype.sum_equiv E _ _ fun m => ?_).symm
  have h : ∀ l, (E m).1 (e l) = e (m.1 l) := fun l => by simp [E]
  rw [Jacobi.Space.contract_relabelLegs ℚ 0 e m.2 (E m).2 h, ofSpace_relabelLegs,
    pairWeight_congr e (pairFormWeight ω (fun a b => k (e a) (e b)) (c ∘ e))
      (pairFormWeight ω k c) (fun z => by rw [← pairFormWeight_map]) m (E m) h]
  rfl

open Classical in
/-- **The sum over ordered pairs is the sum over unordered pairs** when at most one order of each
pair counts. -/
theorem contraction_eq_glueWeighted (k : L → L → ℚ) (hk : ∀ a b, k a b ≠ 0 → k b a = 0)
    (c : L → H) : contraction ω k c = glueWeighted ω k c := by
  let m : PairSet L → LegPairs L := fun P => ⟨P.partner, P.partner_partner⟩
  have hne : ∀ P : PairSet L, pairWeight ω k c P ≠ 0 → ∀ a b, (a, b) ∈ P.pairs ↔
      P.partner a = b ∧ k a b ≠ 0 := by
    intro P hP a b
    have hpos : ∀ p ∈ P.pairs, k p.1 p.2 ≠ 0 := fun p hp h0 =>
      hP (Finset.prod_eq_zero hp (by simp [h0]))
    refine ⟨fun h => ⟨P.partner_fst h, hpos _ h⟩, fun ⟨h, hab⟩ => ?_⟩
    rcases P.cases_point a with ⟨p, hp, rfl | rfl⟩ | hn
    · rw [P.partner_fst hp] at h
      subst h
      exact hp
    · rw [P.partner_snd hp] at h
      subst h
      exact absurd (hk _ _ (hpos p hp)) hab
    · rw [P.partner_of_notMem hn] at h
      subst h
      exact absurd (hk _ _ hab) hab
  have hweight : ∀ P : PairSet L, pairWeight ω k c P ≠ 0 →
      GaussianParts.pairWeight (pairFormWeight ω k c) (m P).1 = pairWeight ω k c P := by
    intro P hP
    refine (Finset.prod_bij (fun p _ => s(p.1, p.2)) (fun p hp => ?_) (fun p hp q hq h => ?_)
      (fun z hz => ?_) fun p hp => ?_).symm
    · have h := mk_mem_movedPairs (m := P.partner) (l := p.1)
        (by rw [P.partner_fst hp]; exact (P.fst_ne_snd p hp).symm)
      rwa [P.partner_fst hp] at h
    · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exact P.eq_of_common p hp q hq p.1 (Or.inl rfl) (Or.inr h1)
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hz
      have hl' : P.partner l ≠ l := (Finset.mem_filter.mp hl).2
      rcases P.cases_point l with ⟨p, hp, rfl | rfl⟩ | hn
      · exact ⟨p, hp, by simp [m, P.partner_fst hp]⟩
      · exact ⟨p, hp, by simp [m, P.partner_snd hp, Sym2.eq_swap]⟩
      · exact absurd (P.partner_of_notMem hn) hl'
    · have h0 : k p.2 p.1 = 0 := hk _ _ fun h0 => hP (Finset.prod_eq_zero hp (by simp [h0]))
      simp [pairFormWeight, h0]
  ext x
  simp only [contraction, glueWeighted, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_bij_ne_zero (fun P _ _ => m P) (fun _ _ _ => Finset.mem_univ _)
    (fun P _ hP Q _ hQ h => ?_) (fun u _ hu => ?_) fun P _ hP => ?_
  · have hP' := left_ne_zero_of_smul hP
    have hQ' := left_ne_zero_of_smul hQ
    have hpq : ∀ a, P.partner a = Q.partner a := fun a => congrFun (congrArg Subtype.val h) a
    refine PairSet.ext (Finset.ext fun ⟨a, b⟩ => ?_)
    rw [hne P hP', hne Q hQ', hpq]
  · have hu' := left_ne_zero_of_smul hu
    let s : Finset (L × L) := Finset.univ.filter fun p =>
      u.1 p.1 = p.2 ∧ p.1 ≠ p.2 ∧ k p.1 p.2 ≠ 0
    have hmem : ∀ p, p ∈ s ↔ u.1 p.1 = p.2 ∧ p.1 ≠ p.2 ∧ k p.1 p.2 ≠ 0 := fun p => by simp [s]
    let P : PairSet L := ⟨s, fun p hp => ((hmem p).mp hp).2.1, fun p hp q hq z hzp hzq => by
      obtain ⟨hp1, -, hp3⟩ := (hmem p).mp hp
      obtain ⟨hq1, -, hq3⟩ := (hmem q).mp hq
      have hp2 : u.1 p.2 = p.1 := by rw [← hp1, u.2]
      have hq2 : u.1 q.2 = q.1 := by rw [← hq1, u.2]
      rcases hzp with h1 | h1 <;> rcases hzq with h2 | h2 <;> rw [h1] at h2
      · exact Prod.ext h2 (by rw [← hp1, ← hq1, h2])
      · exact absurd (hk _ _ hq3)
          (by rw [← h2, show q.1 = p.2 by rw [← hq2, ← h2, hp1]]; exact hp3)
      · exact absurd (hk _ _ hq3)
          (by rw [← h2, show q.2 = p.1 by rw [← hq1, ← h2, hp2]]; exact hp3)
      · exact Prod.ext (by rw [← hp2, ← hq2, h2]) h2⟩
    have hpartner : ∀ l, P.partner l = u.1 l := by
      intro l
      by_cases hl : u.1 l = l
      · rw [hl]
        refine P.partner_of_notMem fun p hp => ⟨fun e => ?_, fun e => ?_⟩ <;> subst e
        · exact ((hmem p).mp hp).2.1 (hl.symm.trans ((hmem p).mp hp).1)
        · exact ((hmem p).mp hp).2.1 (((u.2 p.1).symm.trans
            (congrArg u.1 ((hmem p).mp hp).1)).trans hl)
      · have hne0 : k l (u.1 l) ≠ 0 ∨ k (u.1 l) l ≠ 0 := by
          by_contra hcon
          push Not at hcon
          exact hu' (Finset.prod_eq_zero (mk_mem_movedPairs hl)
            (by simp [pairFormWeight, hcon.1, hcon.2]))
        rcases hne0 with h | h
        · exact P.partner_fst (p := (l, u.1 l)) ((hmem _).mpr ⟨rfl, Ne.symm hl, h⟩)
        · exact P.partner_snd (p := (u.1 l, l)) ((hmem _).mpr ⟨u.2 l, hl, h⟩)
    have hmP : m P = u := Subtype.ext (funext hpartner)
    have hwP : pairWeight ω k c P ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      obtain ⟨hp1, hp2, hp3⟩ := (hmem p).mp hp
      have hz := Finset.prod_ne_zero_iff.mp hu' _
        (mk_mem_movedPairs (m := u.1) (l := p.1) (by rw [hp1]; exact hp2.symm))
      rw [hp1] at hz
      simpa [pairFormWeight, hk _ _ hp3] using hz
    refine ⟨P, Finset.mem_univ _, smul_ne_zero hwP ?_, hmP⟩
    have h0 := right_ne_zero_of_smul hu
    rw [← hmP] at h0
    exact h0
  · rw [hweight P (left_ne_zero_of_smul hP)]
    rfl

omit [DecidableEq L] [DecidableEq M] [Fintype L] [Fintype M] in
/-- The weights add with the coefficients. -/
theorem pairFormWeight_add (k₁ k₂ : L → L → ℚ) (c : L → H) :
    (fun z => pairFormWeight ω k₁ c z + pairFormWeight ω k₂ c z) =
      pairFormWeight ω (k₁ + k₂) c := by
  funext z
  induction z using Sym2.ind with
  | _ a b => simp [pairFormWeight]; ring

/-- **Gluing in two stages adds the coefficients.** -/
theorem sum_glueWeighted (k₁ k₂ : L → L → ℚ) (c : L → H) (x : Jacobi.Space ℚ L) :
    ∑ m : LegPairs L, GaussianParts.pairWeight (pairFormWeight ω k₁ c) m.1 •
        glueWeighted ω (fun a b : {l : L // m.1 l = l} => k₂ a.1 b.1) (fun a => c a.1)
          (Jacobi.Space.contract ℚ 0 m.1 m.2 x) =
      glueWeighted ω (k₁ + k₂) c x := by
  simp only [glueWeighted, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    ← pairFormWeight_add]
  refine Eq.trans ?_ (sum_joinPairs (pairFormWeight ω k₁ c) (pairFormWeight ω k₂ c)
    fun u : LegPairs L => ofSpace (fun y : {l : L // u.1 l = l} => c y.1)
      (Jacobi.Space.contract ℚ 0 u.1 u.2 x))
  refine Finset.sum_congr rfl fun m₁ _ => congrArg _ (Finset.sum_congr rfl fun m₂ _ => ?_)
  rw [contract_contract 0 m₁.2 m₂.2, ofSpace_relabelLegs, pairFormWeight_map]
  rfl

omit [Fintype L] [Fintype M] [DecidableEq M] in
/-- A graph without strut component stays so. -/
theorem strutFree_strutFree (x : Jacobi.Space ℚ L) : strutFree (strutFree x) = strutFree x := by
  refine LinearMap.congr_fun (f := strutFree.comp strutFree) (g := strutFree)
    (Jacobi.Space.hom_ext fun n D => ?_) x
  rw [LinearMap.comp_apply, strutFree_of]
  split_ifs with h
  · rw [strutFree_of, if_pos h]
  · exact map_zero _

omit [Fintype L] [DecidableEq M] [Fintype M] in
/-- The class of a graph without strut component on any vertices. -/
theorem strutFree_cls {V : Type} [Fintype V] (D : Diagram V L) (hD : D.LegsOnVertices) :
    strutFree (D.cls ℚ) = D.cls ℚ := by
  have h : (D.relabel (Fintype.equivFin V)).LegsOnVertices :=
    (legsOnVertices_map_iff D _ _).mpr hD
  rw [Diagram.cls, strutFree_of, if_pos h]

omit [Fintype L] [Fintype M] in
/-- A union of graphs without strut component has none. -/
theorem strutFree_union (x : Jacobi.Space ℚ L) (y : Jacobi.Space ℚ M) :
    strutFree (Jacobi.Space.union ℚ (strutFree x) (strutFree y)) =
      Jacobi.Space.union ℚ (strutFree x) (strutFree y) := by
  refine LinearMap.congr_fun₂
    (f := ((Jacobi.Space.union ℚ).compl₁₂ strutFree strutFree).compr₂ strutFree)
    (g := (Jacobi.Space.union ℚ).compl₁₂ strutFree strutFree)
    (Jacobi.Space.hom_ext fun a D => Jacobi.Space.hom_ext fun b E => ?_) x y
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, strutFree_of]
  split_ifs with hD hE
  · rw [Jacobi.Space.union_of_of]
    exact strutFree_cls _ (hD.sum hE)
  all_goals simp

/-- Gluing makes no strut. -/
theorem strutFree_contract (m : LegPairs L) (x : Jacobi.Space ℚ L) :
    strutFree (Jacobi.Space.contract ℚ 0 m.1 m.2 (strutFree x)) =
      Jacobi.Space.contract ℚ 0 m.1 m.2 (strutFree x) := by
  refine LinearMap.congr_fun
    (f := strutFree.comp ((Jacobi.Space.contract ℚ 0 m.1 m.2).comp strutFree))
    (g := (Jacobi.Space.contract ℚ 0 m.1 m.2).comp strutFree)
    (Jacobi.Space.hom_ext fun n D => ?_) x
  simp only [LinearMap.comp_apply, strutFree_of]
  split_ifs with h
  · rw [← Diagram.cls_fin, Jacobi.Space.contract_cls_of_legsOnVertices h m.2]
    exact strutFree_cls _ (h.glue m.2 _)
  · simp

/-- The coefficient of a pair in a product: one half from the first factor to the second. -/
def crossHalf : L ⊕ M → L ⊕ M → ℚ := precedingHalf leftBeforeRight

omit [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M] in
/-- At most one order of a pair counts. -/
theorem crossHalf_asymm (a b : L ⊕ M) (h : crossHalf a b ≠ 0) : crossHalf b a = 0 := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp [crossHalf, precedingHalf, leftBeforeRight] at h ⊢

/-- The product of two elements given by graphs with named points. -/
theorem star_ofSpace (c : L → H) (d : M → H) (x : Jacobi.Space ℚ L) (y : Jacobi.Space ℚ M) :
    star ω (ofSpace c (strutFree x)) (ofSpace d (strutFree y)) =
      glueWeighted ω crossHalf (Sum.elim c d)
        (Jacobi.Space.union ℚ (strutFree x) (strutFree y)) := by
  have hfin : ∀ {a b : ℕ} (c : Fin a → H) (d : Fin b → H) (x : Jacobi.Space ℚ (Fin a))
      (y : Jacobi.Space ℚ (Fin b)), star ω (ofSpace c x) (ofSpace d y) =
        starPoints ω c d (strutFree x) (strutFree y) := by
    intro a b c d x y
    exact LinearMap.congr_fun₂ (f := (star ω).compl₁₂ (ofSpace c) (ofSpace d))
      (g := (starPoints ω c d).compl₁₂ strutFree strutFree)
      (Jacobi.Space.hom_ext fun n D => Jacobi.Space.hom_ext fun n' E => by
        simp only [LinearMap.compl₁₂_apply, ofSpace_of, star_ofFin]) x y
  rw [ofSpace_eq_fin c (Fintype.equivFin L), ofSpace_eq_fin d (Fintype.equivFin M), hfin,
    ← strutFree_relabelLegs, ← strutFree_relabelLegs, strutFree_strutFree, strutFree_strutFree,
    strutFree_relabelLegs, strutFree_relabelLegs, starPoints_relabelLegs]
  simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  rw [starPoints_apply, chiInverse, LinearMap.comp_apply, strutFree_union]
  exact LinearMap.congr_fun (contraction_eq_glueWeighted ω crossHalf crossHalf_asymm _) _

variable {N : Type} [Fintype N] [DecidableEq N]

/-- The coefficients with the second set of points added. -/
def leftCoeff (k : L → L → ℚ) : L ⊕ N → L ⊕ N → ℚ :=
  fun a b => Sum.elim (fun a => Sum.elim (k a) 0 b) 0 a

/-- The coefficients with the first set of points added. -/
def rightCoeff (k : M → M → ℚ) : L ⊕ M → L ⊕ M → ℚ :=
  fun a b => Sum.elim 0 (fun a => Sum.elim 0 (k a) b) a

omit [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M] in
/-- Pairing points of two sides, the second fixed, is pairing of the sum. -/
theorem pairWeight_sumPairs_id [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    (k : L → L → ℚ) (k' : M → M → ℚ) (c : L → H) (d : M → H) (m : LegPairs L) (m' : LegPairs M) :
    GaussianParts.pairWeight (pairFormWeight ω (leftCoeff k) (Sum.elim c d))
        (sumPairs m (⟨id, fun _ => rfl⟩ : LegPairs M)).1 =
      GaussianParts.pairWeight (pairFormWeight ω k c) m.1 ∧
    GaussianParts.pairWeight (pairFormWeight ω (rightCoeff k') (Sum.elim c d))
        (sumPairs (⟨id, fun _ => rfl⟩ : LegPairs L) m').1 =
      GaussianParts.pairWeight (pairFormWeight ω k' d) m'.1 := by
  refine ⟨?_, ?_⟩ <;>
    rw [pairWeight_sumPairs, pairFormWeight_map, pairFormWeight_map] <;>
    simp [GaussianParts.pairWeight, movedPairs, leftCoeff, rightCoeff]

/-- **A gluing of the first factor before the product.** -/
theorem star_glueWeighted_left (k : L → L → ℚ) (c : L → H) (d : N → H) (x : Jacobi.Space ℚ L)
    (z : Jacobi.Space ℚ N) :
    star ω (glueWeighted ω k c (strutFree x)) (ofSpace d (strutFree z)) =
      glueWeighted ω (leftCoeff k + crossHalf) (Sum.elim c d)
        (Jacobi.Space.union ℚ (strutFree x) (strutFree z)) := by
  classical
  rw [← sum_glueWeighted]
  simp only [glueWeighted, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_sum, map_smul]
  refine Fintype.sum_of_injective (fun m => sumPairs m (⟨id, fun _ => rfl⟩ : LegPairs N))
    (fun p q h => Subtype.ext (funext fun l =>
      Sum.inl_injective (congrFun (congrArg Subtype.val h) (Sum.inl l)))) _ _ (fun u hu => ?_)
    fun m => ?_
  · obtain ⟨a, ha, hne⟩ : ∃ a, u.1 a ≠ a ∧ (a.isRight ∨ (u.1 a).isRight) := by
      by_contra hcon
      push Not at hcon
      have hr : ∀ b, u.1 (Sum.inr b) = Sum.inr b := fun b => by
        by_contra h
        simpa using (hcon _ h).1
      have hl : ∀ l, ∃ l', u.1 (Sum.inl l) = Sum.inl l' := fun l => by
        rcases h : u.1 (Sum.inl l) with l' | b
        · exact ⟨l', rfl⟩
        · have := congrArg u.1 h
          rw [u.2, hr] at this
          exact absurd this Sum.inl_ne_inr
      choose f hf using hl
      refine hu ⟨⟨f, fun l => Sum.inl_injective (β := N) (by rw [← hf, ← hf, u.2])⟩,
        Subtype.ext (funext fun a => ?_)⟩
      rcases a with l | b
      · exact (hf l).symm
      · exact (hr b).symm
    rw [GaussianParts.pairWeight, Finset.prod_eq_zero (mk_mem_movedPairs ha) ?_, zero_smul]
    rcases a with l | b <;> rcases h : u.1 _ with l' | b' <;>
      simp [h, pairFormWeight, leftCoeff] at hne ⊢
  · rw [(pairWeight_sumPairs_id ω k (fun _ _ => 0) c d m ⟨id, fun _ => rfl⟩).1]
    refine congrArg _ ?_
    have hu := contract_union (R := ℚ) 0 (n := (id : N → N)) m.2 (fun _ => rfl) (strutFree x) (strutFree z)
    rw [contract_id, Jacobi.Space.union_relabelLegs_right] at hu
    rw [← strutFree_contract, star_ofSpace, strutFree_contract]
    rw [← glueWeighted_apply]
    change _ = glueWeighted ω _ _ (Jacobi.Space.contract ℚ 0 (Sum.map m.1 id) _
      (Jacobi.Space.union ℚ (strutFree x) (strutFree z)))
    rw [hu]
    erw [glueWeighted_relabelLegs, glueWeighted_relabelLegs]
    congr 2
    · funext a b
      rcases a with a | a <;> rcases b with b | b <;> rfl
    · funext a
      rcases a with a | a <;> rfl

/-- **A gluing of the second factor before the product.** -/
theorem star_glueWeighted_right (k : M → M → ℚ) (c : L → H) (d : M → H) (x : Jacobi.Space ℚ L)
    (z : Jacobi.Space ℚ M) :
    star ω (ofSpace c (strutFree x)) (glueWeighted ω k d (strutFree z)) =
      glueWeighted ω (rightCoeff k + crossHalf) (Sum.elim c d)
        (Jacobi.Space.union ℚ (strutFree x) (strutFree z)) := by
  classical
  rw [← sum_glueWeighted]
  simp only [glueWeighted, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_sum, map_smul]
  refine Fintype.sum_of_injective (fun m => sumPairs (⟨id, fun _ => rfl⟩ : LegPairs L) m)
    (fun p q h => Subtype.ext (funext fun l =>
      Sum.inr_injective (congrFun (congrArg Subtype.val h) (Sum.inr l)))) _ _ (fun u hu => ?_)
    fun m => ?_
  · obtain ⟨a, ha, hne⟩ : ∃ a, u.1 a ≠ a ∧ (a.isLeft ∨ (u.1 a).isLeft) := by
      by_contra hcon
      push Not at hcon
      have hl : ∀ b, u.1 (Sum.inl b) = Sum.inl b := fun b => by
        by_contra h
        simpa using (hcon _ h).1
      have hr : ∀ l, ∃ l', u.1 (Sum.inr l) = Sum.inr l' := fun l => by
        rcases h : u.1 (Sum.inr l) with b | l'
        · have := congrArg u.1 h
          rw [u.2, hl] at this
          exact absurd this Sum.inr_ne_inl
        · exact ⟨l', rfl⟩
      choose f hf using hr
      refine hu ⟨⟨f, fun l => Sum.inr_injective (α := L) (by rw [← hf, ← hf, u.2])⟩,
        Subtype.ext (funext fun a => ?_)⟩
      rcases a with b | l
      · exact (hl b).symm
      · exact (hf l).symm
    rw [GaussianParts.pairWeight, Finset.prod_eq_zero (mk_mem_movedPairs ha) ?_, zero_smul]
    rcases a with l | b <;> rcases h : u.1 _ with l' | b' <;>
      simp [h, pairFormWeight, rightCoeff] at hne ⊢
  · rw [(pairWeight_sumPairs_id ω (fun _ _ => 0) k c d ⟨id, fun _ => rfl⟩ m).2]
    refine congrArg _ ?_
    have hu := contract_union (R := ℚ) 0 (m := (id : L → L)) (fun _ => rfl) m.2 (strutFree x) (strutFree z)
    rw [contract_id, Jacobi.Space.union_relabelLegs_left] at hu
    rw [← strutFree_contract, star_ofSpace, strutFree_contract]
    rw [← glueWeighted_apply]
    change _ = glueWeighted ω _ _ (Jacobi.Space.contract ℚ 0 (Sum.map id m.1) _
      (Jacobi.Space.union ℚ (strutFree x) (strutFree z)))
    rw [hu]
    erw [glueWeighted_relabelLegs, glueWeighted_relabelLegs]
    congr 2
    · funext a b
      rcases a with a | a <;> rcases b with b | b <;> rfl
    · funext a
      rcases a with a | a <;> rfl

/-- **The product is associative.** -/
theorem star_assoc (x y z : Space H) :
    star ω (star ω x y) z = star ω x (star ω y z) := by
  suffices h : (star ω).compr₂ (star ω) =
      (LinearMap.llcomp ℚ _ _ _ ∘ₗ star ω).compl₂ (star ω) from
    LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h x) y) z
  refine hom_ext fun a l D c => hom_ext fun b m E d => hom_ext fun p q F e => ?_
  simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.llcomp_apply]
  by_cases hD : D.LegsOnVertices
  swap
  · simp [ofFin_eq_zero hD]
  by_cases hE : E.LegsOnVertices
  swap
  · simp [ofFin_eq_zero hE]
  by_cases hF : F.LegsOnVertices
  swap
  · simp [ofFin_eq_zero hF]
  have of_eq : ∀ {n r : ℕ} (G : Diagram (Fin n) (Fin r)) (hG : G.LegsOnVertices) (u : Fin r → H),
      ofFin G u = ofSpace u (strutFree (G.cls ℚ)) := fun G hG u => by
    rw [strutFree_cls G hG, Diagram.cls_fin, ofSpace_of]
  rw [of_eq D hD, of_eq E hE, of_eq F hF, star_ofSpace, star_ofSpace, ← strutFree_union,
    ← strutFree_union (E.cls ℚ), star_glueWeighted_left,
    star_glueWeighted_right, strutFree_cls D hD, strutFree_cls E hE, strutFree_cls F hF,
    Jacobi.Space.union_cls_cls, Jacobi.Space.union_cls_cls, strutFree_cls _ (hD.sum hE),
    strutFree_cls _ (hE.sum hF), Jacobi.Space.union_cls_cls, Jacobi.Space.union_cls_cls]
  have hassoc : (D.sum (E.sum F)).cls ℚ = Jacobi.Space.relabelLegs ℚ
      (Equiv.sumAssoc (Fin l) (Fin m) (Fin q)) (((D.sum E).sum F).cls ℚ) := by
    rw [Diagram.sum_assoc D E F, Jacobi.Space.relabelLegs_cls]
    rw [Diagram.sumAssocEquiv, ← Diagram.relabelLegs_relabel_eq_map, Diagram.relabelLegs_relabel,
      Diagram.cls_relabel]
  rw [hassoc, glueWeighted_relabelLegs]
  congr 2
  · funext u v
    rcases u with (u | u) | u <;> rcases v with (v | v) | v <;>
      simp [leftCoeff, rightCoeff, crossHalf]
  · funext u
    rcases u with (u | u) | u <;> rfl

/-- **The bracket satisfies the Jacobi identity.** -/
theorem bracket_jacobi (x y z : Space H) :
    bracket ω x (bracket ω y z) + bracket ω y (bracket ω z x) + bracket ω z (bracket ω x y) = 0 := by
  simp only [bracket_apply, map_sub, star_assoc]
  abel

end Space

end SymplecticJacobi

end FiniteTypeFoundations

end
