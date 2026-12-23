/-
The action of the differential operators on the normal cone on the graded module of a filtration.
-/
import Canon.Lemmas.ComplementaryLemmas.NormalCone.Symbol

/-!
# Graded modules over the differential operators on the normal cone

Let `I` be an ideal of the `k`-algebra `A`, and `M` a module over the differential operators on `A`
with a decreasing filtration `U` such that an operator that shifts the powers of `I` by `i` also
shifts `U` by `i`.  Such an operator `P` acts on the graded group `⨁ U j / U (j + 1)` by
`[m]_j ↦ [P m]_(i + j)`.

## Main results

* `ComplementaryLemmas.gradedClass`: the class `[m]_j` of `m ∈ U j`.
* `ComplementaryLemmas.existsUnique_gradedAction`: if every differential operator on the normal cone is a
  sum of symbols, then the graded group is a module over these operators in one way such that the
  symbol of `P` takes `[m]_j` to `[P m]_(i + j)`.
-/

noncomputable section

open Ideal.AssociatedGradedRing Algebra

namespace ComplementaryLemmas

/-- A multiplicative set of pairs that spans the graph of a map gives one homomorphism of rings. -/
theorem existsUnique_ringHom_of_graph {R E : Type*} [Ring R] [Ring E] (S : Submonoid (R × E))
    (h0 : ∀ p ∈ AddSubgroup.closure (S : Set (R × E)), p.1 = 0 → p.2 = 0)
    (hS : ∀ r, r ∈ AddSubgroup.closure (Prod.fst '' (S : Set (R × E)))) :
    ∃! ρ : R →+* E, ∀ p ∈ S, ρ p.1 = p.2 := by
  have hmem {p : R × E} : p ∈ Subring.closure (S : Set (R × E)) ↔
      p ∈ AddSubgroup.closure (S : Set (R × E)) := by
    rw [Subring.mem_closure_iff, Submonoid.closure_eq]
  let π : Subring.closure (S : Set (R × E)) →+* R := (RingHom.fst R E).comp (Subring.subtype _)
  have hπ : Function.Bijective π := by
    refine ⟨(injective_iff_map_eq_zero π).2 fun x hx =>
      Subtype.ext (Prod.ext hx (h0 _ (hmem.1 x.2) hx)), fun r => ?_⟩
    have hr := hS r
    rw [← AddMonoidHom.coe_fst, ← AddMonoidHom.map_closure] at hr
    obtain ⟨p, hp, rfl⟩ := hr
    exact ⟨⟨p, hmem.2 hp⟩, rfl⟩
  let e := RingEquiv.ofBijective π hπ
  refine ⟨((RingHom.snd R E).comp (Subring.subtype _)).comp e.symm.toRingHom, fun p hp => ?_,
    fun ρ hρ => RingHom.coe_addMonoidHom_injective ?_⟩
  · have h : e.symm p.1 = ⟨p, hmem.2 (AddSubgroup.subset_closure hp)⟩ := e.symm_apply_eq.2 rfl
    exact congrArg (fun x => x.1.2) h
  · refine AddMonoidHom.eq_of_eqOn_dense (eq_top_iff.2 fun r _ => hS r) ?_
    rintro _ ⟨p, hp, rfl⟩
    have h : e.symm p.1 = ⟨p, hmem.2 (AddSubgroup.subset_closure hp)⟩ := e.symm_apply_eq.2 rfl
    exact (hρ p hp).trans (congrArg (fun x => x.1.2) h).symm

section Group

variable {M : Type*} [AddCommGroup M] (U : ℤ → AddSubgroup M)

/-- The graded group `⨁ U j / U (j + 1)` of a decreasing filtration `U`. -/
abbrev GradedGroup : Type _ := DirectSum ℤ fun j => U j ⧸ (U (j + 1)).addSubgroupOf (U j)

/-- The class in `U j / U (j + 1)` of an element `m` of `U j`. -/
def gradedClass (j : ℤ) : U j →+ GradedGroup U :=
  (DirectSum.of (fun j => U j ⧸ (U (j + 1)).addSubgroupOf (U j)) j).comp (QuotientAddGroup.mk' _)

variable {U}

/-- The class of `m ∈ U j` vanishes if and only if `m` lies in `U (j + 1)`. -/
theorem gradedClass_eq_zero_iff {j : ℤ} (m : U j) :
    gradedClass U j m = 0 ↔ (m : M) ∈ U (j + 1) := by
  rw [gradedClass, AddMonoidHom.comp_apply, map_eq_zero_iff _ (DirectSum.of_injective j)]
  exact (QuotientAddGroup.eq_zero_iff m).trans AddSubgroup.mem_addSubgroupOf

/-- The class of an element depends on the element and on the degree alone. -/
theorem gradedClass_congr {i j : ℤ} (h : i = j) {m : U i} {n : U j} (hmn : (m : M) = n) :
    gradedClass U i m = gradedClass U j n := by
  subst h
  rw [Subtype.ext hmn]

/-- The graded group is spanned by the classes. -/
theorem gradedClass_induction {p : GradedGroup U → Prop} (x : GradedGroup U) (h0 : p 0)
    (hc : ∀ j m, p (gradedClass U j m)) (hadd : ∀ x y, p x → p y → p (x + y)) : p x := by
  induction x using DirectSum.induction_on with
  | zero => exact h0
  | of j m => exact QuotientAddGroup.induction_on m (hc j)
  | add x y hx hy => exact hadd x y hx hy

/-- Additive maps that agree on the classes are equal. -/
theorem gradedGroup_hom_ext {N : Type*} [AddCommMonoid N] {f g : GradedGroup U →+ N}
    (h : ∀ j m, f (gradedClass U j m) = g (gradedClass U j m)) : f = g :=
  AddMonoidHom.ext fun x => gradedClass_induction (p := fun x => f x = g x) x
    (by rw [map_zero, map_zero]) h fun x y hx hy => by rw [map_add, map_add, hx, hy]

variable {N : Type*} [AddCommGroup N] {W : ℤ → AddSubgroup N}

/-- An additive map that shifts the filtrations by `i` induces `[m]_j ↦ [f m]_(i + j)`. -/
def gradedMap (i : ℤ) (f : M →+ N) (hf : ∀ j, ∀ m ∈ U j, f m ∈ W (i + j)) :
    GradedGroup U →+ GradedGroup W :=
  DirectSum.toAddMonoid fun j => QuotientAddGroup.lift _
    ((gradedClass W (i + j)).comp ((f.comp (U j).subtype).codRestrict (W (i + j)) fun m =>
      hf j m m.2)) fun m hm => (gradedClass_eq_zero_iff _).2 (by
        rw [add_assoc]
        exact hf (j + 1) m (AddSubgroup.mem_addSubgroupOf.1 hm))

theorem gradedMap_class (i : ℤ) (f : M →+ N) (hf : ∀ j, ∀ m ∈ U j, f m ∈ W (i + j)) (j : ℤ)
    (m : U j) : gradedMap i f hf (gradedClass U j m) = gradedClass W (i + j) ⟨f m, hf j m m.2⟩ := by
  rw [gradedMap, gradedClass, AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of]
  rfl

end Group

section Action

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {I : Ideal A} {M : Type*}
  [AddCommGroup M] [Module (diffOp k A) M] {U : ℤ → AddSubgroup M}
  (hU : ∀ (i : ℤ) (P : diffOp k A), (∀ n : ℕ, ∀ a ∈ I ^ n, P.1 a ∈ I ^ ((n : ℤ) + i).toNat) →
    ∀ j, ∀ m ∈ U j, P • m ∈ U (i + j))
  {R : Type*} [Ring R]
  (s : ∀ (i : ℤ) (P : diffOp k A), (∀ n : ℕ, ∀ a ∈ I ^ n, P.1 a ∈ I ^ ((n : ℤ) + i).toNat) → R)

/-- The pairs of the symbol of an operator and its action on the graded group. -/
def symbolGraph (hs1 : ∀ h, s 0 1 h = 1)
    (hsmul : ∀ i j P Q hP hQ hPQ, s (i + j) (P * Q) hPQ = s i P hP * s j Q hQ) :
    Submonoid (R × AddMonoid.End (GradedGroup U)) where
  carrier := {p | ∃ (i : ℤ) (P : diffOp k A)
    (hP : ∀ n : ℕ, ∀ a ∈ I ^ n, P.1 a ∈ I ^ ((n : ℤ) + i).toNat), p.1 = s i P hP ∧
      ∀ j m, p.2 (gradedClass U j m) = gradedClass U (i + j) ⟨P • m, hU i P hP j m m.2⟩}
  one_mem' := ⟨0, 1, fun n a ha => by simpa using ha, (hs1 _).symm, fun j m =>
    gradedClass_congr (zero_add j).symm (one_smul _ _).symm⟩
  mul_mem' := by
    rintro p q ⟨i, P, hP, hp, hp'⟩ ⟨j, Q, hQ, hq, hq'⟩
    refine ⟨i + j, P * Q, fun n a ha => Ideal.pow_le_pow_right (by omega) (hP _ _ (hQ n a ha)),
      ?_, fun l m => ?_⟩
    · rw [Prod.fst_mul, hp, hq, hsmul _ _ _ _ hP hQ]
    · refine (congrArg p.2 (hq' l m)).trans ((hp' _ _).trans ?_)
      exact gradedClass_congr (add_assoc i j l).symm (mul_smul P Q _).symm

variable {hU s}

/-- If an element of the ring determines its parts, then it determines its action. -/
theorem eq_zero_of_mem_symbolGraph {hs1 : ∀ h, s 0 1 h = 1}
    {hsmul : ∀ i j P Q hP hQ hPQ, s (i + j) (P * Q) hPQ = s i P hP * s j Q hQ}
    {V : ℤ → Type*} [∀ i, AddCommGroup (V i)] (π : ∀ i, R →+ V i)
    (hπ : ∀ i j P hP, i ≠ j → π i (s j P hP) = 0)
    (hπ0 : ∀ i P hP, π i (s i P hP) = 0 →
      ∀ n : ℕ, ∀ a ∈ I ^ n, P.1 a ∈ I ^ ((n : ℤ) + (i + 1)).toNat)
    (hsadd : ∀ i P Q hP hQ hPQ, s i (P + Q) hPQ = s i P hP + s i Q hQ)
    {p : R × AddMonoid.End (GradedGroup U)}
    (hp : p ∈ AddSubgroup.closure (symbolGraph hU s hs1 hsmul : Set _)) (h0 : p.1 = 0) :
    p.2 = 0 := by
  have hs0 (i : ℤ) (h : ∀ n : ℕ, ∀ a ∈ I ^ n, (0 : diffOp k A).1 a ∈ I ^ ((n : ℤ) + i).toNat) :
      s i 0 h = 0 := by
    have h' := hsadd i 0 0 h h fun n a ha => add_mem (h n a ha) (h n a ha)
    simp only [add_zero] at h'
    exact left_eq_add.1 h'
  have hs0' (i : ℤ) {P : diffOp k A}
      (h : ∀ n : ℕ, ∀ a ∈ I ^ n, P.1 a ∈ I ^ ((n : ℤ) + i).toNat) (hP : P = 0) : s i P h = 0 := by
    subst hP
    exact hs0 i h
  have h0' (i : ℤ) {m : M} (hm : (0 : diffOp k A) • m ∈ U i) : gradedClass U i ⟨_, hm⟩ = 0 :=
    (congrArg _ (Subtype.ext (zero_smul _ m))).trans (map_zero _)
  have key (i : ℤ) : ∃ (P : diffOp k A)
      (hP : ∀ n : ℕ, ∀ a ∈ I ^ n, P.1 a ∈ I ^ ((n : ℤ) + i).toNat),
      π i p.1 = π i (s i P hP) ∧ ∀ j m, p.2 (gradedClass U j m) (i + j) =
        gradedClass U (i + j) ⟨P • m, hU i P hP j m m.2⟩ (i + j) := by
    clear h0
    induction hp using AddSubgroup.closure_induction with
    | mem q hq =>
      obtain ⟨l, P, hP, hq, hq'⟩ := hq
      by_cases hil : i = l
      · subst hil
        exact ⟨P, hP, by rw [hq], fun j m => by rw [hq']⟩
      · refine ⟨0, fun n a _ => zero_mem _, by rw [hq, hπ _ _ _ _ hil, hs0, map_zero],
          fun j m => ?_⟩
        rw [hq']
        refine (DirectSum.of_eq_of_ne _ _ _ (by omega)).trans ?_
        exact congrArg (fun x : GradedGroup U => x (i + j)) (h0' _ _).symm
    | zero =>
      refine ⟨0, fun n a _ => zero_mem _, by rw [hs0]; rfl, fun j m => ?_⟩
      exact congrArg (fun x : GradedGroup U => x (i + j)) (h0' _ _).symm
    | add q r _ _ hq hr =>
      obtain ⟨P, hP, hq, hq'⟩ := hq
      obtain ⟨Q, hQ, hr, hr'⟩ := hr
      refine ⟨P + Q, fun n a ha => add_mem (hP n a ha) (hQ n a ha), ?_, fun j m => ?_⟩
      · rw [hsadd _ _ _ hP hQ, map_add, ← hq, ← hr, ← map_add]
        rfl
      · refine (congrArg₂ (· + ·) (hq' j m) (hr' j m)).trans ?_
        refine (DFinsupp.add_apply _ _ _).symm.trans
          (congrArg (fun x : GradedGroup U => x (i + j)) ?_)
        rw [← map_add]
        exact congrArg _ (Subtype.ext (add_smul P Q _).symm)
    | neg q _ hq =>
      obtain ⟨P, hP, hq, hq'⟩ := hq
      have hP' (n : ℕ) (a : A) (ha : a ∈ I ^ n) : (-P).1 a ∈ I ^ ((n : ℤ) + i).toNat :=
        neg_mem (hP n a ha)
      refine ⟨-P, hP', ?_, fun j m => ?_⟩
      · have h := hsadd i (-P) P hP' hP fun n a ha => add_mem (hP' n a ha) (hP n a ha)
        rw [hs0' i _ (neg_add_cancel P)] at h
        rw [eq_neg_of_add_eq_zero_left h.symm, map_neg, ← hq]
        exact map_neg _ _
      · refine (congrArg (- ·) (hq' j m)).trans ?_
        refine (DFinsupp.neg_apply _ _).symm.trans
          (congrArg (fun x : GradedGroup U => x (i + j)) ?_)
        rw [← map_neg]
        exact congrArg _ (Subtype.ext (neg_smul P _).symm)
  refine gradedGroup_hom_ext fun j m => DFinsupp.ext fun l => ?_
  obtain ⟨i, rfl⟩ : ∃ i, l = i + j := ⟨l - j, by omega⟩
  obtain ⟨P, hP, h, h'⟩ := key i
  refine (h' j m).trans (congrArg (fun x : GradedGroup U => x (i + j)) ?_)
  refine (gradedClass_eq_zero_iff _).2 ?_
  have := hU (i + 1) P (hπ0 i P hP (by rw [← h, h0, map_zero])) j m m.2
  rwa [add_right_comm] at this

variable (hU s) in
/-- A ring that is spanned by symbols acts on the graded group through the operators. -/
theorem existsUnique_action_of_symbols (hs1 : ∀ h, s 0 1 h = 1)
    (hsmul : ∀ i j P Q hP hQ hPQ, s (i + j) (P * Q) hPQ = s i P hP * s j Q hQ)
    {V : ℤ → Type*} [∀ i, AddCommGroup (V i)] (π : ∀ i, R →+ V i)
    (hπ : ∀ i j P hP, i ≠ j → π i (s j P hP) = 0)
    (hπ0 : ∀ i P hP, π i (s i P hP) = 0 →
      ∀ n : ℕ, ∀ a ∈ I ^ n, P.1 a ∈ I ^ ((n : ℤ) + (i + 1)).toNat)
    (hsadd : ∀ i P Q hP hQ hPQ, s i (P + Q) hPQ = s i P hP + s i Q hQ)
    (hR : ∀ r, r ∈ AddSubgroup.closure {r | ∃ i P hP, r = s i P hP}) :
    ∃! ρ : R →+* AddMonoid.End (GradedGroup U), ∀ i P hP j m,
      ρ (s i P hP) (gradedClass U j m) = gradedClass U (i + j) ⟨P • m, hU i P hP j m m.2⟩ := by
  have hmem (i : ℤ) (P : diffOp k A)
      (hP : ∀ n : ℕ, ∀ a ∈ I ^ n, P.1 a ∈ I ^ ((n : ℤ) + i).toNat) :
      (s i P hP, (gradedMap i (DistribSMul.toAddMonoidHom M P) (hU i P hP) :
        AddMonoid.End (GradedGroup U))) ∈ symbolGraph hU s hs1 hsmul :=
    ⟨i, P, hP, rfl, fun j m => gradedMap_class i
      (DistribSMul.toAddMonoidHom M P) (hU i P hP) j m⟩
  refine (existsUnique_congr fun ρ => ⟨fun h i P hP j m => ?_, fun h p hp => ?_⟩).1
    (existsUnique_ringHom_of_graph (symbolGraph hU s hs1 hsmul)
      (fun p hp => eq_zero_of_mem_symbolGraph π hπ hπ0 hsadd hp)
      fun r => AddSubgroup.closure_mono ?_ (hR r))
  · exact (congrArg (fun f : AddMonoid.End (GradedGroup U) => f (gradedClass U j m))
      (h _ (hmem i P hP))).trans
        (gradedMap_class i (DistribSMul.toAddMonoidHom M P) (hU i P hP) j m)
  · obtain ⟨i, P, hP, hp, hp'⟩ := hp
    rw [hp]
    exact gradedGroup_hom_ext fun j m => (h i P hP j m).trans (hp' j m).symm
  · rintro _ ⟨i, P, hP, rfl⟩
    exact ⟨_, hmem i P hP, rfl⟩

/-- A linear map that respects the filtrations commutes with the actions of a ring that is spanned
by symbols. -/
theorem gradedMap_action {N : Type*} [AddCommGroup N] [Module (diffOp k A) N]
    {W : ℤ → AddSubgroup N}
    (hW : ∀ (i : ℤ) (P : diffOp k A), (∀ n : ℕ, ∀ a ∈ I ^ n, P.1 a ∈ I ^ ((n : ℤ) + i).toNat) →
      ∀ j, ∀ m ∈ W j, P • m ∈ W (i + j))
    (f : M →+ N) (hf : ∀ j, ∀ m ∈ U j, f m ∈ W (0 + j))
    (hfD : ∀ (P : diffOp k A) m, f (P • m) = P • f m)
    {ρ : R →+* AddMonoid.End (GradedGroup U)} {ρ' : R →+* AddMonoid.End (GradedGroup W)}
    (hρ : ∀ i P hP j m,
      ρ (s i P hP) (gradedClass U j m) = gradedClass U (i + j) ⟨P • m, hU i P hP j m m.2⟩)
    (hρ' : ∀ i P hP j m,
      ρ' (s i P hP) (gradedClass W j m) = gradedClass W (i + j) ⟨P • m, hW i P hP j m m.2⟩)
    (hR : ∀ r, r ∈ AddSubgroup.closure {r | ∃ i P hP, r = s i P hP}) (r : R) (x : GradedGroup U) :
    gradedMap 0 f hf (ρ r x) = ρ' r (gradedMap 0 f hf x) := by
  let F : R →+ GradedGroup U →+ GradedGroup W :=
    (AddMonoidHom.compHom (gradedMap 0 f hf)).comp ρ.toAddMonoidHom
  let G : R →+ GradedGroup U →+ GradedGroup W :=
    (AddMonoidHom.compHom.flip (gradedMap 0 f hf)).comp ρ'.toAddMonoidHom
  have h : F = G := by
    refine AddMonoidHom.eq_of_eqOn_dense (eq_top_iff.2 fun r _ => hR r) ?_
    rintro _ ⟨i, P, hP, rfl⟩
    refine gradedGroup_hom_ext fun j m => ?_
    refine (congrArg (gradedMap 0 f hf) (hρ i P hP j m)).trans ?_
    refine Eq.trans ?_ (congrArg (ρ' (s i P hP)) (gradedMap_class 0 f hf j m)).symm
    rw [gradedMap_class, hρ']
    exact gradedClass_congr (by omega) (hfD P m)
  exact congrArg (fun F : R →+ GradedGroup U →+ GradedGroup W => F r x) h

/-- **The action of the differential operators on the normal cone.**  If they are spanned by
symbols, then they act on the graded group of the filtration `U` in exactly one way such that the
symbol of `P` takes the class of `m ∈ U j` to the class of `P m ∈ U (i + j)`. -/
theorem existsUnique_gradedAction (hU : ∀ (i : ℤ) (P : diffOp k A),
    (∀ n : ℕ, ∀ a ∈ I ^ n, P.1 a ∈ I ^ ((n : ℤ) + i).toNat) → ∀ j, ∀ m ∈ U j, P • m ∈ U (i + j))
    (hI : ∀ Q, Q ∈ AddSubgroup.closure {Q : diffOp k I.AssociatedGradedRing |
      ∃ i P hP, Q = symbol i P hP}) :
    ∃! ρ : diffOp k I.AssociatedGradedRing →+* AddMonoid.End (GradedGroup U), ∀ i P hP j m,
      ρ (symbol i P hP) (gradedClass U j m) =
        gradedClass U (i + j) ⟨P • m, hU i P hP j m m.2⟩ := by
  refine existsUnique_action_of_symbols (V := fun _ => (Σ n : ℕ, ↥(I ^ n)) → I.AssociatedGradedRing)
    hU (fun i P hP => symbol i P hP) ?_ ?_
    (fun i => AddMonoidHom.mk' (fun Q x => if 0 ≤ (x.1 : ℤ) + i then GradedRing.proj (gradedPiece I)
      ((x.1 : ℤ) + i).toNat (Q.1 (mk I x.1 x.2)) else 0) ?_) ?_ ?_ ?_ hI
  · refine fun h => diffOp_ext fun n a => (symbol_mk h n a).trans ?_
    rw [if_pos (by omega)]
    exact class_congr (by omega) rfl
  · exact fun i j P Q hP hQ hPQ => symbol_mul hP hQ hPQ
  · intro Q Q'
    refine funext fun x => ?_
    rw [Pi.add_apply]
    split_ifs
    · exact map_add (GradedRing.proj (gradedPiece I) _) (Q.1 _) (Q'.1 _)
    · rw [add_zero]
  · intro i j P hP hij
    refine funext fun x => ?_
    change (if _ then GradedRing.proj (gradedPiece I) _ ((symbol j P hP).1 _) else _) = _
    rw [symbol_mk]
    split_ifs with hi hj
    · rw [GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_ne _ (LinearMap.mem_range_self _ _) (by omega)
    · exact map_zero _
    · rfl
  · intro i P hP h
    refine (symbol_eq_zero_iff hP).1 (diffOp_ext fun n a => ?_)
    have h := congrFun h ⟨n, a⟩
    change (if _ then GradedRing.proj (gradedPiece I) _ ((symbol i P hP).1 _) else _) = _ at h
    rw [symbol_mk] at h ⊢
    split_ifs at h ⊢ with hi
    · rw [GradedRing.proj_apply] at h
      exact (DirectSum.decompose_of_mem_same (gradedPiece I)
        (LinearMap.mem_range_self _ _)).symm.trans h
    · rfl
  · exact fun i P Q hP hQ hPQ => symbol_add hP hQ

end Action

end ComplementaryLemmas
