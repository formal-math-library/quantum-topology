import Canon.Lemmas.FurtherTheory.GoldmanTuraev.CompletedLoops
import Canon.Lemmas.GoldmanTuraev.Completion.Carries
import Canon.Lemmas.GoldmanTuraev.Completion.Connected
import Canon.Lemmas.Goldman.Loops.ConjugacyClasses
import Canon.Lemmas.KashiwaraVergne.Friedrichs
import Canon.Lemmas.StatementNotions.CompleteHopf.FreeGroup

/-!
# The completed space of loops as a quotient of the completed group algebra

For a complete algebra `B` let `|B|` be its quotient by the closed span of the commutators.  For the
completed group algebra `B = lim Kπ ⧸ I^m` of a planar surface this quotient is the completion
`lim K|π| ⧸ |I^m|` of the space spanned by the free homotopy classes of loops.

## Main results

* `Checks.CompletedLoops.exists_quotient`: the completion of a quotient is the quotient of the
  completion by a closure.
* `Checks.CompletedLoops.exists_loopClass`: the completed space of loops is `|B|`.
* `Checks.CompletedLoops.exists_isIso`: a group-like expansion extends to an isomorphism of complete
  Hopf algebras, which induces the map of the completed spaces of loops.
-/

noncomputable section

-- Mathlib's own default.
set_option maxSynthPendingDepth 3

namespace Checks.CompletedLoops

open GoldmanTuraev StatementNotions GroupAlgebra Group

section Quotient

variable {k M N P : Type*} [CommRing k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup P] [Module k P] {F : ℕ → Submodule k M} {G : ℕ → Submodule k N} {f : M →ₗ[k] N}

/-- **Completion of a quotient.**  Let `N` be the completion of `M` for a decreasing filtration and
`p` a map of `M` onto `P`.  The completion of `P` for the images of the steps is the quotient of `N`
by the closure of the kernel of `p`. -/
theorem exists_quotient (h : IsCompletion F G f) (hF : Antitone F) (p : M →ₗ[k] P)
    (hp : Function.Surjective p) {F' : ℕ → Submodule k P} (hF' : ∀ m, (F m).map p = F' m) :
    ∃ q : N →ₗ[k] filtrationCompletion F', Function.Surjective q ∧
      (∀ x, q (f x) = filtrationCompletion.of F' (p x)) ∧
      (∀ m, ∀ z ∈ G m, q z ∈ filtrationCompletion.filtration F' m) ∧
      ∀ z, q z = 0 ↔ ∀ m, ∃ c ∈ LinearMap.ker p, z - f c ∈ G m := by
  obtain rfl : (fun m => (F m).map p) = F' := funext hF'
  obtain ⟨e, he⟩ := h.exists_equiv
  have hle : ∀ m, F m ≤ ((F m).map p).comap p := fun m => Submodule.le_comap_map p (F m)
  let T : filtrationCompletion F →ₗ[k] filtrationCompletion fun m => (F m).map p :=
    (LinearMap.pi fun m => (F m).mapQ _ p (hle m) ∘ₗ LinearMap.proj m ∘ₗ
      (filtrationCompletion F).subtype).codRestrict _ fun s m m' => by
        obtain ⟨a, ha, ha'⟩ := s.2 m m'
        exact ⟨p a, congrArg ((F m).mapQ _ p (hle m)) ha,
          congrArg ((F m').mapQ _ p (hle m')) ha'⟩
  have hT : ∀ m z x, z - f x ∈ G m → (T (e z)).1 m = ((F m).map p).mkQ (p x) := fun m z x hx =>
    congrArg ((F m).mapQ _ p (hle m)) ((he m z x).2 hx)
  refine ⟨T ∘ₗ e.toLinearMap, fun s => ?_, fun x => Subtype.ext (funext fun m => hT m _ x (by
    rw [sub_self]; exact zero_mem _)), fun m z hz => (hT m z 0 (by rwa [map_zero, sub_zero])).trans
    (by rw [map_zero, map_zero]), fun z => ⟨fun hz m => ?_, fun hz => ?_⟩⟩
  · choose b hb using fun m => ((F m).map p).mkQ_surjective (s.1 m)
    have hb' : ∀ m, b (m + 1) - b m ∈ (F m).map p := fun m => by
      obtain ⟨a, ha, ha'⟩ := s.2 m (m + 1)
      have h1 := (Submodule.Quotient.eq _).1 (ha.trans (hb m).symm)
      have h2 := Submodule.map_mono (hF m.le_succ)
        ((Submodule.Quotient.eq _).1 (ha'.trans (hb (m + 1)).symm))
      have h3 := sub_mem h1 h2
      rwa [sub_sub_sub_cancel_left] at h3
    have hstep : ∀ m (a : {a // p a = b m}), ∃ y ∈ F m, p (a + y) = b (m + 1) := fun m a => by
      obtain ⟨y, hy, hpy⟩ := hb' m
      exact ⟨y, hy, by rw [map_add, a.2, hpy, add_sub_cancel]⟩
    choose y hy hpy using hstep
    let a : ∀ m, {a // p a = b m} := fun m => m.rec ⟨(hp (b 0)).choose, (hp (b 0)).choose_spec⟩
      fun m a => ⟨a + y m a, hpy m a⟩
    have ha : ∀ m m', m ≤ m' → (a m').1 - (a m).1 ∈ F m := fun m m' hm => by
      induction m', hm using Nat.le_induction with
      | base => rw [sub_self]; exact zero_mem _
      | succ m' hm ih =>
        have h1 := add_mem (hF hm (hy m' (a m'))) ih
        rwa [← add_sub_assoc, add_comm] at h1
    obtain ⟨z, hz⟩ := h.exists_limit (a := fun m => (a m).1) ha
    exact ⟨z, Subtype.ext (funext fun m => (hT m z _ (hz m)).trans (by rw [(a m).2, hb m]))⟩
  · obtain ⟨x, hx⟩ := h.exists_sub_mem m z
    have h1 := (hT m z x hx).symm.trans (congrFun (congrArg Subtype.val hz) m)
    obtain ⟨y, hy, hyx⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
    refine ⟨x - y, by rw [LinearMap.mem_ker, map_sub, hyx, sub_self], ?_⟩
    have h2 := add_mem hx (h.mem_iff.2 hy)
    rwa [sub_add, ← map_sub] at h2
  · refine Subtype.ext (funext fun m => ?_)
    obtain ⟨c, hc, hzc⟩ := hz m
    exact (hT m z c hzc).trans (by rw [LinearMap.mem_ker.1 hc, map_zero]; rfl)

end Quotient

section Loops

variable (K : Type*) [Field K] {n : ℕ} (P : PlanarSurface n)

/-- The powers of the augmentation ideal are the steps of the augmentation filtration. -/
private theorem augPow_eq (G : Type*) [Group G] (m : ℕ) :
    augPow K G m = FurtherTheory.augmentationPower K G m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [augPow_succ, augSub_eq_span, ih]
    refine le_antisymm (Submodule.mul_le.2 fun x hx y hy => ?_) (Submodule.span_le.2 ?_)
    · induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, rfl⟩ := hx
        exact FurtherTheory.of_sub_one_mul_mem g hy
      | zero => rw [zero_mul]; exact zero_mem _
      | add x x' _ _ h h' => rw [add_mul]; exact add_mem h h'
      | smul r x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
    · rintro _ ⟨g, a, ha, rfl⟩
      exact Submodule.mul_mem_mul (Submodule.subset_span ⟨g, rfl⟩) ha

/-- The filtration of the space of loops is the image of the powers of the augmentation ideal. -/
theorem map_augPow (m : ℕ) : (augPow K P.Pi m).map (loopClass K P) = loopFiltration K P m := by
  rw [loopFiltration_eq_map, augPow_eq]
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun a ha => ?_)
    (Submodule.map_mono (Submodule.span_le.2 ?_))
  · rw [Submodule.mem_comap, ← loopFiltration_eq_map]
    exact FurtherTheory.mapDomain_mem_loopFiltration ha
  · rintro _ ⟨h, g, rfl⟩
    have h1 := FurtherTheory.wordProduct_mem (K := K) (γ := (id : P.Pi → P.Pi)) (List.ofFn g)
    rw [List.length_ofFn] at h1
    rw [ofFn_sub_one]
    exact FurtherTheory.mul_mem_augmentationPower_right _ h1

/-- Two loops have the same free class exactly when they are conjugate. -/
theorem classOf_eq_iff {P : PlanarSurface n} {a b : P.Pi} :
    P.classOf a = P.classOf b ↔ IsConj a b := by
  refine ⟨fun h => ?_, fun h => (PlanarSurface.classOf_eq_of_isConj P h).symm⟩
  obtain ⟨e, he⟩ := Goldman.exists_conj_of_freeClassOf_eq h
  exact isConj_iff.2 ⟨MulOpposite.op (FundamentalGroup.fromPath e),
    MulOpposite.unop_injective he.symm⟩

/-- The space spanned by the free homotopy classes of loops is the quotient of the group algebra by
the span of the commutators. -/
theorem ker_loopClass : LinearMap.ker (loopClass K P) =
    Submodule.span K {c | ∃ x y : MonoidAlgebra K P.Pi, c = x * y - y * x} := by
  refine le_antisymm (fun a ha => ?_) (Submodule.span_le.2 ?_)
  · let s : Goldman.FreeLoopClass P.carrier → P.Pi := Function.invFun P.classOf
    have hs : ∀ g, P.classOf (s (P.classOf g)) = P.classOf g := fun g => Function.invFun_eq ⟨g, rfl⟩
    let L : LoopModule K P →ₗ[K] MonoidAlgebra K P.Pi :=
      Finsupp.linearCombination K fun x => MonoidAlgebra.single (s x) 1
    have h1 : ∀ a, a - L (loopClass K P a) ∈
        Submodule.span K {c | ∃ x y : MonoidAlgebra K P.Pi, c = x * y - y * x} := fun a => by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        rw [map_add, map_add, add_sub_add_comm]
        exact add_mem ha hb
      | single g r =>
        obtain ⟨c, hc⟩ := isConj_iff.1 (classOf_eq_iff.1 (hs g))
        have h2 : L (loopClass K P (.single g r)) = .single (s (P.classOf g)) r := by
          change L (Finsupp.mapDomain P.classOf (Finsupp.single g r)) = _
          rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, MonoidAlgebra.smul_single,
            smul_eq_mul, mul_one]
        refine Submodule.subset_span ⟨.single (c * s (P.classOf g)) r, .single c⁻¹ 1, ?_⟩
        rw [h2, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, hc,
          inv_mul_cancel_left, mul_one, one_mul]
    have h2 := h1 a
    rwa [LinearMap.mem_ker.1 ha, map_zero, sub_zero] at h2
  · rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [zero_mul, mul_zero]
    | add x x' h h' => rw [add_mul, mul_add, map_add, map_add, h, h']
    | single g r =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => rw [zero_mul, mul_zero]
      | add y y' h h' => rw [add_mul, mul_add, map_add, map_add, h, h']
      | single g' r' =>
        have h1 : P.classOf (g * g') = P.classOf (g' * g) :=
          classOf_eq_iff.2 (isConj_iff.2 ⟨g⁻¹, by group⟩)
        rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_comm r']
        change Finsupp.mapDomain P.classOf (Finsupp.single _ _) =
          Finsupp.mapDomain P.classOf (Finsupp.single _ _)
        rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, h1]

/-- **The completed space of loops.**  The completion `lim K|π| ⧸ |I^m|` of the space spanned by the
free homotopy classes of loops is the quotient of the completed group algebra `lim Kπ ⧸ I^m` by the
closed span of its commutators. -/
theorem exists_loopClass :
    ∃ q : GroupAlgebraCompletion K P.Pi →ₗ[K] filtrationCompletion (loopFiltration K P),
      Function.Surjective q ∧
      (∀ a, q (GroupAlgebraCompletion.of K P.Pi a) = filtrationCompletion.of _ (loopClass K P a)) ∧
      (∀ m, ∀ z ∈ GroupAlgebraCompletion.filtration K P.Pi m,
        q z ∈ filtrationCompletion.filtration (loopFiltration K P) m) ∧
      ∀ z, q z = 0 ↔ ∀ m, ∃ c ∈ Submodule.span K
        {c | ∃ x y : GroupAlgebraCompletion K P.Pi, c = x * y - y * x},
        z - c ∈ GroupAlgebraCompletion.filtration K P.Pi m := by
  have h1 : Function.Surjective (loopClass K P) := fun x =>
    let ⟨a, ha⟩ := Finsupp.mapDomain_surjective P.classOf_surjective x
    ⟨.ofCoeff a, ha⟩
  obtain ⟨q, hq, hq', hfil, hker⟩ := exists_quotient isCompletion_groupAlgebra
    (augPow_antitone K P.Pi) (loopClass K P) h1 (map_augPow K P)
  refine ⟨q, hq, hq', hfil, fun z => (hker z).trans (forall_congr' fun m => ⟨?_, ?_⟩)⟩
  · rintro ⟨c, hc, hz⟩
    rw [ker_loopClass] at hc
    have h2 := Submodule.mem_map_of_mem (f := (GroupAlgebraCompletion.of K P.Pi).toLinearMap) hc
    rw [Submodule.map_span] at h2
    refine ⟨_, Submodule.span_mono ?_ h2, hz⟩
    rintro _ ⟨_, ⟨x, y, rfl⟩, rfl⟩
    exact ⟨_, _, by rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_mul]⟩
  · rintro ⟨c, hc, hz⟩
    obtain ⟨a, ha, hca⟩ : ∃ a ∈ LinearMap.ker (loopClass K P),
        c - GroupAlgebraCompletion.of K P.Pi a ∈ GroupAlgebraCompletion.filtration K P.Pi m := by
      rw [ker_loopClass]
      clear hz
      induction hc using Submodule.span_induction with
      | mem c hc =>
        obtain ⟨x, y, rfl⟩ := hc
        obtain ⟨a, ha⟩ := exists_sub_of_mem m x
        obtain ⟨b, hb⟩ := exists_sub_of_mem m y
        refine ⟨a * b - b * a, Submodule.subset_span ⟨a, b, rfl⟩, ?_⟩
        replace ha : GroupAlgebraCompletion.proj K P.Pi m x = _ :=
          sub_eq_zero.1 ((map_sub _ _ _).symm.trans ha)
        replace hb : GroupAlgebraCompletion.proj K P.Pi m y = _ :=
          sub_eq_zero.1 ((map_sub _ _ _).symm.trans hb)
        change GroupAlgebraCompletion.proj K P.Pi m _ = 0
        simp only [map_sub, map_mul, ha, hb, sub_self]
      | zero => exact ⟨0, zero_mem _, by rw [map_zero, sub_zero]; exact zero_mem _⟩
      | add c c' _ _ h h' =>
        obtain ⟨⟨a, ha, h⟩, ⟨a', ha', h'⟩⟩ := And.intro h h'
        exact ⟨a + a', add_mem ha ha', by rw [map_add, add_sub_add_comm]; exact add_mem h h'⟩
      | smul r c _ h =>
        obtain ⟨a, ha, h⟩ := h
        exact ⟨r • a, Submodule.smul_mem _ r ha, by
          rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ r h⟩
    exact ⟨a, ha, by simpa using add_mem hz hca⟩

end Loops

section Expansion

open KV GradedCompletion

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ : P.Pi →* Ass K (Fin n)} {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}

/-- The series complete the group algebra by every group-like expansion. -/
theorem isCompletion_expansion (h : IsGroupLikeExpansion γ θ) :
    IsCompletion (augPow K P.Pi) (degreeGE (FreeAlgebra.gradedPart K (Fin n)))
      (MonoidAlgebra.lift K (Ass K (Fin n)) P.Pi θ).toLinearMap := by
  have h1 : ∀ α, Ass.coeff [] (θ α) = 1 := fun α => by
    have h2 := Ass.mem_degreeGE_iff_coeff.1 (h.sub_one_mem α) [] one_pos
    rwa [map_sub, Ass.coeff_one, if_pos rfl, sub_eq_zero] at h2
  have h2 := h.sub_one_sub_gen_mem
  have hc := isCompletion_degreeGE (𝒜 := FreeAlgebra.gradedPart K (Fin n))
  have hmem : ∀ m a, a ∈ augPow K P.Pi m →
      MonoidAlgebra.lift K (Ass K (Fin n)) P.Pi θ a ∈
        degreeGE (FreeAlgebra.gradedPart K (Fin n)) m := fun m a ha =>
    FurtherTheory.lift_mem_degreeGE h1 (augPow_eq K P.Pi m ▸ ha)
  refine isCompletion_of_forall (augPow_antitone K _) (degreeGE_antitone _) (fun m a =>
    ⟨fun ha => ?_, hmem m a⟩) (fun m z => ?_) (fun z hz => hc.eq_zero hz) fun a ha => ?_
  · rw [augPow_eq]
    exact FurtherTheory.mem_augmentationPower_of_lift_mem h.2.1.1.2 h1 h2 ha
  · obtain ⟨a, -, ha⟩ := FurtherTheory.exists_sub_lift_mem h1 h2 (m := 0) (b := z)
      (by rw [degreeGE_zero]; exact Submodule.mem_top) m
    exact ⟨a, ha⟩
  · exact hc.exists_limit (a := fun m => MonoidAlgebra.lift K (Ass K (Fin n)) P.Pi θ (a m))
      fun m m' hm => by
        rw [← map_sub]
        exact hmem m _ (ha m m' hm)

/-- Lie series are primitive. -/
private theorem map_freeComul_of_mem_lie {x : Ass K (Fin n)} (hx : x ∈ lie K (Fin n)) :
    map (Associator.freeComul K (Fin n)) freeComul_mem x =
      gradedLeft (FreeAlgebra.gradedPart K (Fin n)) x +
        gradedRight (FreeAlgebra.gradedPart K (Fin n)) x :=
  GradedCompletion.ext fun d => by
    rw [map_add, component_gradedLeft, component_gradedRight, component_map]
    exact mem_lie_iff_freeComul.1 hx d

/-- **The map `|θ|`.**  A group-like expansion `θ` extends to an isomorphism `Θ` of complete Hopf
algebras from the completed group algebra `lim Kπ ⧸ I^m` to the series, whose variables are
primitive.  The map on the completed space of loops is the one that `Θ` induces on the quotients by
the closed spans of the commutators. -/
theorem exists_isIso (h : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f)
    (H : CompleteHopfAlgebra (GroupAlgebraCompletion.filtration K P.Pi)
      (GroupAlgebraCompletion.filtration K (P.Pi × P.Pi))
      (GroupAlgebraCompletion.includeLeft K P.Pi) (GroupAlgebraCompletion.includeRight K P.Pi)
      (GroupAlgebraCompletion.comul K P.Pi)) :
    ∃ (H' : CompleteHopfAlgebra (A₂ := GradedCompletion (tensorFiltration
          (FreeAlgebra.gradedPart K (Fin n)) (FreeAlgebra.gradedPart K (Fin n))))
        (degreeGE (FreeAlgebra.gradedPart K (Fin n))) (degreeGE _) (gradedLeft _) (gradedRight _)
        (map (Associator.freeComul K (Fin n)) freeComul_mem))
      (Θ : GroupAlgebraCompletion K P.Pi →ₐ[K] Ass K (Fin n))
      (q : GroupAlgebraCompletion K P.Pi →ₗ[K] filtrationCompletion (loopFiltration K P)),
      H.IsIso H' Θ ∧ (∀ g, Θ (GroupAlgebraCompletion.of K P.Pi (.single g 1)) = θ g) ∧
      Function.Surjective q ∧ (∀ z, q z = 0 ↔ ∀ m, ∃ c ∈ Submodule.span K
        {c | ∃ x y : GroupAlgebraCompletion K P.Pi, c = x * y - y * x},
        z - c ∈ GroupAlgebraCompletion.filtration K P.Pi m) ∧
      ∀ z, completedLoops f (q z) = Ass.cyclicClass (Θ z) := by
  obtain ⟨q, hq, hq', hfil, hker⟩ := exists_loopClass K P
  obtain ⟨H', Θ, h1, h2⟩ := exists_isIso_of_graded freeComul_mem (isCompletion_expansion h)
    (s := Set.univ) Subgroup.closure_univ (fun g _ => by
      obtain ⟨u, hu, e⟩ := h.1 g
      rw [MonoidAlgebra.lift_single, one_smul, e]
      refine map_exp_of_primitive _ ?_ (map_freeComul_of_mem_lie hu)
      refine mem_degreeGE.1 (Ass.mem_degreeGE_iff_coeff.2 fun w hw => ?_) 0 one_pos
      rw [List.length_eq_zero_iff.1 (Nat.lt_one_iff.1 hw)]
      exact coeff_nil_of_mem_lie hu) H
  refine ⟨H', Θ, q, h1, fun g => ?_, hq, hker, fun z => funext fun c => ?_⟩
  · rw [h2, MonoidAlgebra.lift_single, one_smul]
  · obtain ⟨a, ha⟩ := exists_sub_of_mem (c.length + 1) z
    have h3 : Θ (z - GroupAlgebraCompletion.of K P.Pi a) ∈
        degreeGE (FreeAlgebra.gradedPart K (Fin n)) (c.length + 1) := by
      rw [← h1.2.1]
      exact Submodule.mem_map_of_mem ha
    have h4 : q z - filtrationCompletion.of (loopFiltration K P) (loopClass K P a) ∈
        filtrationCompletion.filtration (loopFiltration K P) (c.length + 1) := by
      rw [← hq', ← LinearMap.map_sub]
      exact hfil _ _ ha
    rw [FurtherTheory.completedLoops_eq_of_sub_mem hf
      (FurtherTheory.coeff_nil_of_exp h.1) h4 c.length.lt_succ_self]
    refine (congrFun (FurtherTheory.extendLoops_mapDomain hf a) c).trans ?_
    have h5 := FurtherTheory.cyclicClass_eq_zero (Ass.mem_degreeGE_iff_coeff.1 h3)
      c.length.lt_succ_self
    rw [map_sub, map_sub, Pi.sub_apply, sub_eq_zero, h2] at h5
    exact h5.symm

end Expansion

end Checks.CompletedLoops
