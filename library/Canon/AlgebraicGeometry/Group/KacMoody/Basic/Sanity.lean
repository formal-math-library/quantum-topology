import Canon.Lemmas.ComplementaryLemmas.KacMoody.IntegralA1
import Canon.Lemmas.ComplementaryLemmas.KacMoody.Uniqueness
import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.TitsSystem
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
open CategoryTheory LaurentPolynomial Module Submodule

universe u

namespace KacMoodyRootDatum
variable {I X : Type*} [Finite I] [DecidableEq I] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {D : KacMoodyRootDatum I X} {k G : Type*} [Field k] [Group G]

/-- In positive rank the Borel subgroup of a Kac–Moody Tits system is proper. -/
theorem TitsSystem.borel_ne_top [Nonempty I] (S : D.TitsSystem k G) : S.borel ≠ ⊤ := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨n, hn⟩ := S.toWeyl_surjective (D.cartan.toCoxeterMatrix.simple i)
  obtain ⟨b, -, hb⟩ := S.not_normalizes i n hn
  rw [h] at hb
  exact hb (Subgroup.mem_top _)

/-- The simple root groups `x_i(k)` lie in the unipotent radical `U`. -/
theorem TitsSystem.rootHom_mem_unipotentRadical (S : D.TitsSystem k G) (i : I)
    (a : Multiplicative k) : S.rootHom i a ∈ S.unipotentRadical := by
  have hs := D.cartan.toCoxeterMatrix.toCoxeterSystem.length_simple i
  simp only [CoxeterMatrix.toCoxeterSystem_simple] at hs
  have := S.conj_rootHom_mem i 1 a (by
    rw [map_one, one_mul, CoxeterSystem.length_one, hs]; exact one_pos)
  simpa using this

/-- In rank `0` the group is its own Borel subgroup (`W = 1`, so `N ⊆ B`). -/
theorem TitsSystem.borel_eq_top_of_isEmpty [IsEmpty I] (S : D.TitsSystem k G) :
    S.borel = ⊤ := by
  have hW : ∀ w : D.cartan.toCoxeterMatrix.Group, w = 1 := fun w => by
    obtain ⟨ω, -, rfl⟩ := D.cartan.toCoxeterMatrix.toCoxeterSystem.exists_isReduced w
    cases ω with
    | nil => simp
    | cons i _ => exact isEmptyElim i
  have hN : S.normalizer ≤ S.borel := fun n hn => (S.toWeyl_eq_one_iff ⟨n, hn⟩).mp (hW _)
  rw [← S.sup_eq_top, sup_eq_left.mpr hN]

/-- The rank-`0` Kac–Moody root datum on `X = ℤ` (empty Cartan matrix). -/
def rankZero : KacMoodyRootDatum Empty ℤ where
  cartan := 0
  root := Empty.elim
  coroot := Empty.elim
  coroot_root i := i.elim
  cartan_isGeneralizedCartan := ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim⟩

/-- The split torus `Hom(ℤ, kˣ)` carries a rank-`0` Kac–Moody Tits system (`B = N = T = G`). -/
theorem nonempty_titsSystem_rankZero (k : Type*) [Field k] :
    Nonempty (rankZero.TitsSystem k (Multiplicative ℤ →* kˣ)) := by
  have hW : ∀ w : rankZero.cartan.toCoxeterMatrix.Group, w = 1 := fun w => by
    obtain ⟨ω, -, rfl⟩ := rankZero.cartan.toCoxeterMatrix.toCoxeterSystem.exists_isReduced w
    cases ω with
    | nil => simp
    | cons i _ => exact i.elim
  have hid : (MonoidHom.id (Multiplicative ℤ →* kˣ)).range = ⊤ :=
    MonoidHom.range_eq_top.mpr Function.surjective_id
  exact ⟨{
    borel := ⊤
    unipotentRadical := ⊥
    normalizer := ⊤
    torus := MonoidHom.id _
    toWeyl := 1
    rootHom := fun i => i.elim
    torus_injective := Function.injective_id
    rootHom_injective := fun i => i.elim
    torus_range := by rw [inf_top_eq, hid]
    toWeyl_surjective := fun w => ⟨1, by rw [hW w]; rfl⟩
    toWeyl_eq_one_iff := fun n => by simp
    sup_eq_top := sup_idem _
    bruhat := fun i => i.elim
    not_normalizes := fun i => i.elim
    unipotentRadical_le := bot_le
    unipotentRadical_normal := fun b _ u hu => by
      rw [Subgroup.mem_bot] at hu ⊢; simp [hu]
    torus_sup := by rw [sup_bot_eq, hid]
    torus_inf := inf_bot_eq _
    torus_conj_rootHom := fun i => i.elim
    normalizer_conj_torus := fun i => i.elim
    conj_rootHom_mem := fun i => i.elim }⟩

end KacMoodyRootDatum

namespace ComplementaryLemmas

open KacMoodyRootDatum MatrixGroups

section Minimal

open MinimalKacMoody SL2Presentation

variable {I X : Type} [Finite I] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (D : KacMoodyRootDatum I X) (k : Type) [Field k]

/-- The torus acts on the simple root groups through the simple roots. -/
theorem torus_mul_rootHom (t : Multiplicative X →* kˣ) (i : I) (a : k) :
    torus D k t * rootHom D k 1 i (.ofAdd a) =
      rootHom D k 1 i (.ofAdd (t (.ofAdd (D.root i)) * a)) * torus D k t := by
  rw [MinimalKacMoody.torus_mul_rootHom, Units.val_one, zpow_one]

/-- The lift of a simple reflection exchanges the root groups of `α_i` and `-α_i`. -/
theorem weylLift_mul_rootHom (i : I) (a : k) :
    weylLift D k [i] * rootHom D k 1 i (.ofAdd a) =
      rootHom D k (-1) i (.ofAdd (-a)) * weylLift D k [i] := by
  have h := (MinimalKacMoody.relations D k i).weyl_conj a
  rw [mul_inv_eq_iff_eq_mul] at h
  simpa [weylLift, weyl] using h

/-- The root groups of two orthogonal simple roots commute. -/
theorem commute_rootHom {i j : I} (hij : i ≠ j) (h : D.cartan i j = 0) (a b : Multiplicative k) :
    Commute (rootHom D k 1 i a) (rootHom D k 1 j b) :=
  MinimalKacMoody.commute_rootHom hij h 1 a b

/-- The root groups of `α_i` and `-α_j` commute for `i ≠ j`. -/
theorem commute_rootHom_neg {i j : I} (hij : i ≠ j) (a b : Multiplicative k) :
    Commute (rootHom D k 1 i a) (rootHom D k (-1) j b) :=
  MinimalKacMoody.commute_rootHom_neg hij a b

/-- Every simple root gives a homomorphism from `SL₂(k)`. -/
theorem existsUnique_rankOne (i : I) : ∃! φ : SL(2, k) →* D.MinimalKacMoodyGroup k,
    φ.comp upper = rootHom D k 1 i ∧ φ.comp lower = rootHom D k (-1) i ∧
      φ.comp diag = (torus D k).comp (IntegrableLattice.cocharacter D k i) :=
  (MinimalKacMoody.relations D k i).existsUnique_hom

/-- In rank zero the group is its torus, and the torus acts faithfully. -/
theorem torus_bijective [IsEmpty I] : Function.Bijective (torus D k) := by
  refine ⟨fun t u h ↦ MonoidHom.ext fun x ↦ ?_, fun g ↦ ?_⟩
  · let M : IntegrableLattice D :=
      { basis := Unit
        weight _ := x.toAdd
        degree _ := 0
        divPow _ := isEmptyElim
        divPow_zero _ := isEmptyElim
        divPow_comp _ := isEmptyElim
        weight_of_ne_zero _ := isEmptyElim
        degree_of_ne_zero _ := isEmptyElim
        bracket_self := isEmptyElim
        bracket_of_ne {i} := isEmptyElim i
        serre _ i := isEmptyElim i
        exists_divPow_eq_zero _ := isEmptyElim }
    have h1 (t : Multiplicative X →* kˣ) : rep k M (torus D k t) (.single () 1) () = t x := by
      rw [rep_torus, M.torusEnd_apply, Finsupp.single_eq_same, mul_one]
      rfl
    exact Units.ext (by rw [← h1, h, h1])
  · induction g using MinimalKacMoody.induction_on with
    | torus t => exact ⟨t, rfl⟩
    | rootHom s i a => exact isEmptyElim i
    | mul g h hg hh =>
      obtain ⟨t, rfl⟩ := hg
      obtain ⟨u, rfl⟩ := hh
      exact ⟨t * u, map_mul _ t u⟩

/-- In type `A₁` the group is `SL₂(k)`, and `B` and `U` consist of upper triangular matrices. -/
theorem exists_mulEquiv_typeA₁ : ∃ e : TypeA1.datum.MinimalKacMoodyGroup k ≃* SL(2, k),
    (∀ g, g ∈ borel TypeA1.datum k ↔ e g 1 0 = 0) ∧
      ∀ g, g ∈ unipotentRadical TypeA1.datum k ↔ e g 0 0 = 1 ∧ e g 1 0 = 0 ∧ e g 1 1 = 1 :=
  ⟨TypeA1.equivSL k, fun _ ↦ TypeA1.mem_borel k, fun _ ↦ TypeA1.mem_unipotentRadical k⟩

variable [DecidableEq I]

/-- For every root datum and every field the group carries a Tits system with Borel subgroup `B`, in
which the torus and the simple root groups are embedded. -/
theorem exists_titsSystem : ∃ S : D.TitsSystem k (D.MinimalKacMoodyGroup k),
    S.borel = borel D k ∧ S.unipotentRadical = unipotentRadical D k ∧ S.torus = torus D k ∧
      S.rootHom = rootHom D k 1 :=
  ⟨KacMoodyGroup.titsSystem D k, rfl, rfl, rfl, rfl⟩

/-- The root groups of the simple roots and of their negatives lie in `U` and `U⁻`. -/
theorem rootHom_mem (i : I) (a : Multiplicative k) :
    rootHom D k 1 i a ∈ unipotentRadical D k ∧
      rootHom D k (-1) i a ∈ MinimalKacMoodyGroup.unipotentRadicalNeg D k := by
  have h : D.cartan.toCoxeterMatrix.toCoxeterSystem.IsReduced ([] ++ [i]) :=
    (congrArg _ (CoxeterSystem.wordProd_singleton _ i)).trans (CoxeterSystem.length_simple _ i)
  exact ⟨Subgroup.subset_closure ⟨[], i, a, h, by simp [weylLift]⟩,
    Subgroup.subset_closure ⟨[], i, a, h, by simp [weylLift]⟩⟩

/-- In type `A₁` the Borel subgroups `B` and `B⁻` meet in the torus. -/
theorem borel_inf_borelNeg : borel TypeA1.datum k ⊓ MinimalKacMoodyGroup.borelNeg TypeA1.datum k =
    (torus TypeA1.datum k).range := by
  let S : Subgroup SL(2, k) :=
    { carrier := {g | g 0 1 = 0}
      one_mem' := by simp
      mul_mem' := fun {g h} (hg : _ = _) (hh : _ = _) ↦ by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hg, hh]
      inv_mem' := fun {g} (hg : _ = _) ↦ by
        simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hg] }
  have h1 : MinimalKacMoodyGroup.borelNeg TypeA1.datum k ≤ S.comap (TypeA1.equivSL k) := by
    refine sup_le ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact congrFun (congrFun (TypeA1.matrixRep_torus k t) 0) 1
    · rw [MinimalKacMoodyGroup.unipotentRadicalNeg, TypeA1.realRootGroup_eq]
      rintro _ ⟨a, rfl⟩
      exact congrFun (congrFun (TypeA1.matrixRep_rootHom_neg_one k a.toAdd) 0) 1
  refine le_antisymm (fun g hg ↦ ?_) (le_inf le_sup_left le_sup_left)
  have h2 := (TypeA1.mem_borel k).1 hg.1
  have h3 : TypeA1.matrixRep k g 0 1 = 0 := h1 hg.2
  have hd := TypeA1.det_matrixRep k g
  rw [Matrix.det_fin_two, h2, mul_zero, sub_zero] at hd
  refine ⟨zpowersHom _ (Units.mk0 _ (left_ne_zero_of_mul_eq_one hd)),
    (TypeA1.equivSL k).injective (Subtype.ext ?_)⟩
  refine (TypeA1.matrixRep_torus k _).trans (?_ : _ = TypeA1.matrixRep k g)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h2, h3, inv_eq_of_mul_eq_one_right hd]

end Minimal

section Integral

variable {I X : Type u} [Finite I] [DecidableEq I] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {D : KacMoodyRootDatum I X} (G G' : IntegralKacMoodyGroup.{u} D)

/-- Two integral Kac–Moody groups of the same type are isomorphic, with their subgroups. -/
theorem exists_mulEquiv : ∃ e : ∀ R : CommRingCat.{u}, G.functor.obj R ≃* G'.functor.obj R,
    (∀ {R S : CommRingCat.{u}} (φ : R ⟶ S) (g : G.functor.obj R),
      e S ((G.functor.map φ).hom g) = (G'.functor.map φ).hom (e R g)) ∧
    (∀ R g, e R g ∈ G'.borel R ↔ g ∈ G.borel R) ∧
      ∀ R g, e R g ∈ G'.unipotentRadical R ↔ g ∈ G.unipotentRadical R :=
  ⟨IntegralKacMoody.equiv G G', fun φ ↦ IntegralKacMoody.equiv_map G G' _ φ,
    IntegralKacMoody.equiv_mem_borel G G', IntegralKacMoody.equiv_mem_unipotentRadical G G'⟩

/-- Without roots and without a torus the group is trivial. -/
theorem subsingleton_points {I X : Type} [IsEmpty I] [DecidableEq I] [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Subsingleton X] {D : KacMoodyRootDatum I X}
    (G : IntegralKacMoodyGroup.{0} D) (R : CommRingCat.{0}) : Subsingleton (G.functor.obj R) := by
  have h1 (g : D.MinimalKacMoodyGroup ℚ) : g = 1 := by
    obtain ⟨t, rfl⟩ := (torus_bijective D ℚ).2 g
    rw [show t = 1 from MonoidHom.ext fun x ↦ by
      rw [show x = 1 from Subsingleton.elim (α := X) _ _, map_one, map_one], map_one]
  have h2 : IntegralKacMoody.regularFunctions D ≤
      (Int.castRingHom (D.MinimalKacMoodyGroup ℚ → ℚ)).range := by
    classical
    refine Subring.closure_le.2 ?_
    rintro _ ⟨M, b, b', rfl⟩
    refine ⟨if b = b' then 1 else 0, funext fun g ↦ ?_⟩
    rw [h1 g, map_one, Module.End.one_apply, Finsupp.single_apply]
    split_ifs <;> simp
  refine ⟨fun g h ↦ G.value_injective R (RingHom.ext fun f ↦ ?_)⟩
  obtain ⟨n, hn⟩ := h2 f.2
  rw [show f = n from Subtype.ext hn.symm, map_intCast, map_intCast]

/-- In type `A₁` the points over a ring `R` are `SL₂(R)`, and `B` and `U` consist of upper
triangular matrices. -/
theorem exists_mulEquiv_specialLinearGroup (G : IntegralKacMoodyGroup.{0} TypeA1.datum) :
    ∃ e : ∀ R : CommRingCat.{0}, G.functor.obj R ≃* SL(2, R),
      (∀ {R S : CommRingCat.{0}} (φ : R ⟶ S) (g : G.functor.obj R),
        e S ((G.functor.map φ).hom g) = Matrix.SpecialLinearGroup.map φ.hom (e R g)) ∧
      (∀ R g, g ∈ G.borel R ↔ e R g 1 0 = 0) ∧
        ∀ R g, g ∈ G.unipotentRadical R ↔ e R g 0 0 = 1 ∧ e R g 1 0 = 0 ∧ e R g 1 1 = 1 := by
  obtain ⟨e, h1, h2, h3⟩ := exists_mulEquiv G TypeA1.integral
  exact ⟨e, h1, fun R g ↦ (h2 R g).symm, fun R g ↦ (h3 R g).symm⟩

/-- The group `SL₂` is an integral Kac–Moody group, and so are its base changes. -/
theorem exists_baseChange_eq (k : Type u) [CommRing k] :
    ∃ G : IntegralKacMoodyGroup.{u} TypeA1.datum, ∀ A : CommAlgCat.{u} k,
      ∃ e : (G.baseChange k).obj A ≃* SL(2, A), (∀ g, g ∈ G.baseChangeBorel k A ↔ e g 1 0 = 0) ∧
        ∀ g, g ∈ G.baseChangeUnipotentRadical k A ↔ e g 0 0 = 1 ∧ e g 1 0 = 0 ∧ e g 1 1 = 1 :=
  ⟨TypeA1.integral, fun _ ↦ ⟨MulEquiv.refl _, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩⟩

end Integral

end ComplementaryLemmas

namespace Submodule
variable (k : Type*) [Field k]

/-- The coordinate line `k e_i ⊆ k³`. -/
abbrev e (i : Fin 3) : Fin 3 → k := Pi.single i 1

theorem e_notMem_span_pair {i j l : Fin 3} (hi : i ≠ l) (hj : j ≠ l) :
    e k l ∉ span k {e k i, e k j} := by
  rw [mem_span_pair]; rintro ⟨a, b, h⟩
  have := congrFun h l
  simp [Ne.symm hi, Ne.symm hj] at this

theorem e_notMem_span_singleton {i l : Fin 3} (hi : i ≠ l) : e k l ∉ span k {e k i} := by
  rw [mem_span_singleton]; rintro ⟨a, h⟩
  have := congrFun h l
  simp [Ne.symm hi] at this

/-- The line `k e_i` as a vertex. -/
def line (i : Fin 3) : {W : Submodule k (Fin 3 → k) // W ≠ ⊥ ∧ W ≠ ⊤} :=
  ⟨span k {e k i}, fun h => by simpa using congrFun (span_singleton_eq_bot.mp h) i,
    fun h => e_notMem_span_singleton k (l := i + 1) (by fin_cases i <;> decide) (h ▸ mem_top)⟩

/-- The plane `k e_0 + k e_1` as a vertex. -/
def plane₀₁ : {W : Submodule k (Fin 3 → k) // W ≠ ⊥ ∧ W ≠ ⊤} :=
  ⟨span k {e k 0, e k 1}, fun h => by
      have := subset_span (R := k) (s := {e k 0, e k 1}) (Set.mem_insert _ _)
      rw [h, SetLike.mem_coe, mem_bot] at this
      simpa using congrFun this 0,
    fun h => e_notMem_span_pair k (l := 2) (by decide) (by decide) (h ▸ mem_top)⟩

/-- In `k³` (Webb: `𝔽₂³`) the line `k e_0` and the plane `k e_0 + k e_1` are adjacent. -/
theorem incidenceGraph_adj_line_plane :
    (incidenceGraph k (Fin 3 → k)).Adj (line k 0) (plane₀₁ k) := by
  rw [incidenceGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => e_notMem_span_singleton k (i := 0) (l := 1) (by decide) ?_, Or.inl ?_⟩
  · have hv := congrArg Subtype.val h
    simp only [line, plane₀₁] at hv
    rw [hv]; exact subset_span (Set.mem_insert_of_mem _ rfl)
  · exact span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

/-- Two distinct lines of `k³` are not adjacent (the graph is not complete). -/
theorem incidenceGraph_not_adj_lines :
    ¬ (incidenceGraph k (Fin 3 → k)).Adj (line k 0) (line k 1) := by
  rw [incidenceGraph, SimpleGraph.fromRel_adj]
  rintro ⟨-, h | h⟩
  · exact e_notMem_span_singleton k (i := 1) (l := 0) (by decide) (h (mem_span_singleton_self _))
  · exact e_notMem_span_singleton k (i := 0) (l := 1) (by decide) (h (mem_span_singleton_self _))

/-- Adjacent vertices have different dimensions (in `dim 3`: every edge joins a line and a
plane). -/
theorem incidenceGraph_adj_finrank_ne {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {W W' : {W : Submodule k V // W ≠ ⊥ ∧ W ≠ ⊤}}
    (h : (incidenceGraph k V).Adj W W') : finrank k W.1 ≠ finrank k W'.1 := by
  rw [incidenceGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨hne, hle | hle⟩ := h
  · exact (finrank_lt_finrank_of_lt (lt_of_le_of_ne hle fun e => hne (Subtype.ext e))).ne
  · exact (finrank_lt_finrank_of_lt (lt_of_le_of_ne hle fun e => hne (Subtype.ext e.symm))).ne'

/-- A line has no proper nonzero subspace: the building of `GL_1` has no vertex. -/
theorem incidenceGraph_isEmpty_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (h : finrank k V = 1) :
    IsEmpty {W : Submodule k V // W ≠ ⊥ ∧ W ≠ ⊤} := by
  refine ⟨fun ⟨W, hb, ht⟩ => ht (eq_top_of_finrank_eq ?_)⟩
  have h1 := finrank_le W
  have h0 : finrank k W ≠ 0 := fun e => hb (finrank_eq_zero.mp e)
  omega

end Submodule
