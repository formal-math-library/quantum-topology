import Canon.Lemmas.ComplementaryLemmas.SphereClass.Basic
import Canon.Lemmas.FoundationalLemmas.OmegaExamples.RealizationCWComplex
import Canon.Lemmas.FoundationalLemmas.OmegaExamples.SingularWeakEquivalence
import Canon.Topology.CWComplex.HomotopyType

/-!
# Maps of cohomology theories are determined by CW complexes

Two maps of cohomology theories are equal if they have the same values on CW complexes in all
degrees from some degree on. Every space has a CW approximation, so the maps agree on all spaces in
these degrees. The group of a pair `(X, Y)` is a subgroup of the group of the double of `X` along
`Y`, so they agree on pairs. The connecting homomorphism of `(X × ℝ, X × (ℝ - 0))` takes this to the
spaces in the next lower degree.

## Main results

* `ComplementaryLemmas.MapsOfTheories.eq_of_agree`: maps that agree on spaces in high degrees.
* `ComplementaryLemmas.MapsOfTheories.eq_of_agree_of_cw`: maps that agree on CW complexes in high degrees.
-/

universe u

open CategoryTheory Opposite TopPair GeneralizedCohomologyTheory unitInterval

namespace ComplementaryLemmas.MapsOfTheories

/-- Two maps of theories have the same value in degree `n` on the pair `P`. -/
def Agree {E F : CohomologyTheory.{u}} (f g : ∀ n, E.A n ⟶ F.A n) (n : ℤ) (P : TopPair.{u}) :
    Prop :=
  ∀ x, ((f n).app (op P)).hom x = ((g n).app (op P)).hom x

variable {E F : CohomologyTheory.{u}} {f g : ∀ n, E.A n ⟶ F.A n} {n : ℤ} {P Q : TopPair.{u}}

/-- Naturality on elements. -/
theorem app_map (f : ∀ n, E.A n ⟶ F.A n) (n : ℤ) (q : P ⟶ Q) (x : (E.A n).obj (op Q)) :
    ((f n).app (op P)).hom (((E.A n).map q.op).hom x) =
      ((F.A n).map q.op).hom (((f n).app (op Q)).hom x) :=
  congrArg (fun p => p.hom x) ((f n).naturality q.op)

/-- Agreement passes along a map of pairs that is injective on classes of the target theory. -/
theorem Agree.of_injective (h : Agree f g n P) (q : P ⟶ Q)
    (hq : Function.Injective ((F.A n).map q.op).hom) : Agree f g n Q := fun x =>
  hq ((app_map f n q x).symm.trans ((h _).trans (app_map g n q x)))

/-- Agreement passes back along a map of pairs that is surjective on classes of the source. -/
theorem Agree.of_surjective (h : Agree f g n Q) (q : P ⟶ Q)
    (hq : Function.Surjective ((E.A n).map q.op).hom) : Agree f g n P := fun x => by
  obtain ⟨y, rfl⟩ := hq x
  exact (app_map f n q y).trans ((congrArg _ (h y)).trans (app_map g n q y).symm)

/-! ### Doubles -/

section Double

variable (P)

/-- Two copies of the space `X`, connected by the cylinder over the subspace `Y`. -/
abbrev double : TopCat.{u} :=
  TopCat.of {q : P.fst × I // q.2 = 0 ∨ q.2 = 1 ∨ q.1 ∈ Set.range P.map}

/-- The middle of the interval. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

theorem half_pos : 0 < half := one_half_pos (α := ℝ)

theorem half_lt_one : half < 1 := one_half_lt_one (α := ℝ)

/-- The second copy with the adjacent half of the cylinder. -/
def upper : Set (double P) := {q | half ≤ q.1.2}

/-- The second copy. -/
def top : Set (double P) := {q | q.1.2 = 1}

/-- The condition of excision. -/
theorem closure_top_subset : closure (top P) ⊆ interior (upper P) := by
  have h : Continuous fun q : double P => q.1.2 := by fun_prop
  have hc : IsClosed (top P) := isClosed_eq h continuous_const
  rw [hc.closure_eq]
  exact fun q hq => interior_maximal (fun _ => le_of_lt) (isOpen_lt continuous_const h)
    (half_lt_one.trans_eq (Eq.symm hq))

/-- The projection of the double to the space. -/
def fold : double P ⟶ P.fst := TopCat.ofHom ⟨fun q => q.1.1, by fun_prop⟩

/-- The inclusion of the second copy. -/
def second : P.fst ⟶ TopCat.of ↥(upper P) :=
  TopCat.ofHom ⟨fun x => ⟨⟨(x, 1), .inr (.inl rfl)⟩, half_lt_one.le⟩, by fun_prop⟩

/-- The upper half contracts to the second copy. -/
theorem homotopic_second : ((ofSubset (upper P)).map ≫ fold P ≫ second P).hom.Homotopic
    (𝟙 (TopCat.of ↥(upper P)) : _ ⟶ TopCat.of ↥(upper P)).hom := by
  refine ⟨⟨⟨fun q => ⟨⟨(q.2.1.1.1, max (σ q.1) q.2.1.1.2), ?_⟩, ?_⟩, ?_⟩, fun q => ?_, fun q => ?_⟩⟩
  · obtain h | h | h := q.2.1.2
    · exact absurd h (ne_of_gt (half_pos.trans_le q.2.2))
    · exact .inr (.inl (le_antisymm le_one' (h.symm.le.trans (le_max_right _ _))))
    · exact .inr (.inr h)
  · exact le_trans (show half ≤ q.2.1.1.2 from q.2.2) (le_max_right _ _)
  · fun_prop
  · refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    change max (σ 0) _ = 1
    rw [symm_zero]
    exact max_eq_left le_one'
  · refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    change max (σ 1) _ = _
    rw [symm_one]
    exact max_eq_right nonneg'

/-- So the classes of the pair are classes on the double. -/
theorem injective_map_j (F : CohomologyTheory.{u}) (n : ℤ) :
    Function.Injective ((F.A n).map (j (ofSubset (upper P))).op).hom := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  obtain ⟨y, rfl⟩ := (F.exact_right m _ w).1 hw
  refine (F.exact_mid m (ofSubset (upper P)) y).2 ⟨pull F m (fold P ≫ second P) y, ?_⟩
  exact (pull_pull F m (ofSubset (upper P)).map _ y).trans
    ((pull_eq_of_homotopic F m (homotopic_second P) y).trans (SphereClass.pull_id F m y))

/-- The complement of the second copy, with its part in the upper half. -/
abbrev lowerPair : TopPair.{u} := complPair (upper P) (top P)

/-- The part of the cylinder lies over the subspace. -/
theorem mem_range (q : (lowerPair P).snd) : q.1.1.1.1 ∈ Set.range P.map := by
  obtain h | h | h := q.1.1.2
  · exact absurd h (ne_of_gt (half_pos.trans_le q.2))
  · exact absurd h q.1.2
  · exact h

/-- The projection of the lower part to the pair. -/
noncomputable def toPair : lowerPair P ⟶ P :=
  TopPair.ofHom (TopCat.ofHom ⟨fun q => q.1.1.1, by fun_prop⟩)
    (TopCat.ofHom ⟨fun q => (mem_range P q).choose, P.isEmbedding_map.continuous_iff.2 <|
      (show Continuous fun q : (lowerPair P).snd => q.1.1.1.1 by fun_prop).congr
        fun q => (mem_range P q).choose_spec.symm⟩) (by
    ext q
    exact (mem_range P q).choose_spec)

/-- The first copy of the space. -/
def first : P.fst ⟶ (lowerPair P).fst :=
  TopCat.ofHom ⟨fun x => ⟨⟨(x, 0), .inl rfl⟩, zero_ne_one (α := I)⟩, by fun_prop⟩

/-- The copy of the subspace halfway. -/
noncomputable def middle : P.snd ⟶ (lowerPair P).snd :=
  TopCat.ofHom ⟨fun y => ⟨⟨⟨(P.map y, half), .inr (.inr ⟨y, rfl⟩)⟩,
    half_lt_one.ne⟩, le_refl half⟩, by fun_prop⟩

/-- In the lower part the copy halfway moves to the first copy. -/
theorem homotopic_middle : (middle P ≫ (lowerPair P).map).hom.Homotopic (P.map ≫ first P).hom := by
  refine ⟨⟨⟨fun q => ⟨⟨(P.map q.2, min (σ q.1) half), .inr (.inr ⟨q.2, rfl⟩)⟩, ne_of_lt
    ((min_le_right _ _).trans_lt half_lt_one)⟩, by fun_prop⟩,
      fun q => ?_, fun q => ?_⟩⟩
  · refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    change min (σ 0) half = half
    rw [symm_zero]
    exact min_eq_right le_one'
  · refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    change min (σ 1) half = 0
    rw [symm_one]
    exact min_eq_left nonneg'

/-- The projection of the lower part is injective on classes. -/
theorem injective_toPair (F : CohomologyTheory.{u}) (n : ℤ) :
    Function.Injective ((F.A n).map (toPair P).op).hom := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hj : ((F.A (m + 1)).map (j P).op).hom w = 0 := by
    have e : incl.map (first P) ≫ j (lowerPair P) ≫ toPair P = j P := by
      ext x
      · exact x.elim
      · rfl
    rw [← e]
    refine (map_map_comp F (m + 1) (incl.map (first P))
      (j (lowerPair P) ≫ toPair P) w).symm.trans ?_
    refine (congrArg _ ((map_map_comp F (m + 1) (j (lowerPair P)) (toPair P) w).symm.trans
      (congrArg _ hw))).trans ?_
    exact (congrArg _ (map_zero _)).trans (map_zero _)
  obtain ⟨y, rfl⟩ := (F.exact_right m P w).1 hj
  obtain ⟨z, hz⟩ := (F.exact_mid m (lowerPair P) (pull F m (Hom.snd (toPair P)) y)).1
    ((congrArg (fun q => q.hom y) ((F.δ m).naturality (toPair P).op)).trans hw)
  refine (F.exact_mid m P y).2 ⟨pull F m (first P) z, ?_⟩
  have e : middle P ≫ Hom.snd (toPair P) = 𝟙 P.snd := by
    ext y
    exact P.isEmbedding_map.injective (mem_range P (middle P y)).choose_spec
  have hy : pull F m (middle P) (pull F m (Hom.snd (toPair P)) y) = y :=
    (pull_pull F m (middle P) (Hom.snd (toPair P)) y).trans
      ((congrArg (fun q => pull F m q y) e).trans (SphereClass.pull_id F m y))
  refine (pull_pull F m P.map (first P) z).trans ((pull_eq_of_homotopic F m
    (homotopic_middle P) z).symm.trans ((pull_pull F m (middle P) _ z).symm.trans ?_))
  exact (congrArg _ hz).trans hy

end Double

/-- Maps of theories that agree on the double agree on the pair. -/
theorem Agree.of_double (h : Agree f g n (incl.obj (double P))) : Agree f g n P := by
  have hE := E.excision n (double P) (upper P) (top P) (closure_top_subset P)
  refine ((h.of_injective _ (injective_map_j P F n)).of_surjective
    (excisionMap (double P) (upper P) (top P)) fun x => ?_).of_injective _ (injective_toPair P F n)
  exact ⟨_, congrArg (fun q => q.hom x)
    (IsIso.inv_hom_id ((E.A n).map (excisionMap (double P) (upper P) (top P)).op))⟩

open SphereClass in
/-- Maps of theories that agree on pairs in degree `n + 1` agree on spaces in degree `n`. -/
theorem agree_of_succ
    (hf : ∀ n, E.δ n ≫ f (n + 1) = Functor.whiskerLeft (proj₂.op ⋙ incl.op) (f n) ≫ F.δ n)
    (hg : ∀ n, E.δ n ≫ g (n + 1) = Functor.whiskerLeft (proj₂.op ⋙ incl.op) (g n) ≫ F.δ n)
    (h : ∀ P, Agree f g (n + 1) P) (X : TopCat.{u}) : Agree f g n (incl.obj X) := by
  intro x
  let P : TopPair.{u} := TopPair.of (A := times X {v : ℝ // v ≠ 0}) (X := times X ℝ)
    (TopCat.ofHom ⟨fun q => (q.1, q.2.1), by fun_prop⟩) (.prodMap .id .subtypeVal)
  obtain ⟨c, hc, -⟩ := existsUnique_sides E n X fun b => if b then 0 else x
  let u (q : ∀ n, E.A n ⟶ F.A n) : (incl.op ⋙ F.A n).obj (op P.snd) :=
    ((q n).app (op (incl.obj P.snd))).hom c
  have hu : ((F.δ n).app (op P)).hom (u f) = ((F.δ n).app (op P)).hom (u g) :=
    (congrArg (fun q => q.hom c) (NatTrans.congr_app (hf n) (op P))).symm.trans
      ((h P _).trans (congrArg (fun q => q.hom c) (NatTrans.congr_app (hg n) (op P))))
  obtain ⟨z, hz⟩ := (F.exact_mid n P (u f - u g)).1 ((map_sub _ _ _).trans (sub_eq_zero.2 hu))
  have hs (b : Bool) : pull F n (slice X (sign b)) (u f - u g) =
      ((f n).app (op (incl.obj X))).hom (if b then 0 else x) -
        ((g n).app (op (incl.obj X))).hom (if b then 0 else x) := by
    rw [← hc b]
    exact (map_sub _ _ _).trans (congrArg₂ (· - ·) (app_map f n _ c).symm (app_map g n _ c).symm)
  have hh : (slice X (sign false) ≫ P.map).hom.Homotopic (slice X (sign true) ≫ P.map).hom :=
    ⟨⟨⟨fun q => (q.2, (1 - q.1) * (sign false).1 + q.1 * (sign true).1), by fun_prop⟩,
      fun y => Prod.ext rfl (show (1 - (0 : I)) * (sign false).1 + (0 : I) * (sign true).1 =
        (sign false).1 by simp), fun y => Prod.ext rfl (show (1 - (1 : I)) * (sign false).1 +
          (1 : I) * (sign true).1 = (sign true).1 by simp)⟩⟩
  have key : pull F n (slice X (sign false)) (u f - u g) =
      pull F n (slice X (sign true)) (u f - u g) := by
    rw [← hz]
    exact (pull_pull F n (slice X _) P.map z).trans ((pull_eq_of_homotopic F n hh z).trans
      (pull_pull F n (slice X _) P.map z).symm)
  refine sub_eq_zero.1 ((hs false).symm.trans (key.trans ((hs true).trans ?_)))
  exact (congrArg₂ (· - ·) (map_zero _) (map_zero _)).trans (sub_zero 0)

/-- Two maps of cohomology theories are equal if they agree on all spaces in the degrees from some
degree on. -/
theorem eq_of_agree
    (hf : ∀ n, E.δ n ≫ f (n + 1) = Functor.whiskerLeft (proj₂.op ⋙ incl.op) (f n) ≫ F.δ n)
    (hg : ∀ n, E.δ n ≫ g (n + 1) = Functor.whiskerLeft (proj₂.op ⋙ incl.op) (g n) ≫ F.δ n)
    (N : ℤ) (h : ∀ n, N ≤ n → ∀ X, Agree f g n (incl.obj X)) : f = g := by
  have key (k : ℕ) : ∀ n, N - k ≤ n → ∀ P, Agree f g n P := by
    induction k with
    | zero => exact fun n hn P => (h n (by simpa using hn) _).of_double
    | succ k ih =>
      intro n hn P
      refine (agree_of_succ hf hg (ih (n + 1) ?_) _).of_double
      push_cast at hn
      linarith
  funext n
  ext P x
  exact key (N - n).toNat n (by have := Int.self_le_toNat (N - n); linarith) P.unop x

/-- The realisation of a simplicial set is a CW complex. -/
theorem hasCWHomotopyType_toTop (X : SSet.{u}) : Topology.HasCWHomotopyType (SSet.toTop.obj X) :=
  let := FoundationalLemmas.OmegaExamples.realizationCWComplex X
  have := SSet.t2Space_toTop (X := X)
  ⟨SSet.toTop.obj X, inferInstance, ({} : Topology.CWSpace (SSet.toTop.obj X)), ⟨.refl _⟩⟩

/-- Two maps of cohomology theories are equal if they agree on all CW complexes in the degrees from
some degree on. -/
theorem eq_of_agree_of_cw
    (hf : ∀ n, E.δ n ≫ f (n + 1) = Functor.whiskerLeft (proj₂.op ⋙ incl.op) (f n) ≫ F.δ n)
    (hg : ∀ n, E.δ n ≫ g (n + 1) = Functor.whiskerLeft (proj₂.op ⋙ incl.op) (g n) ≫ F.δ n)
    (N : ℤ) (h : ∀ n, N ≤ n → ∀ X : TopCat.{u}, Topology.HasCWHomotopyType X →
      Agree f g n (incl.obj X)) : f = g := by
  refine eq_of_agree hf hg N fun n hn X => (h n hn _ (hasCWHomotopyType_toTop
    (TopCat.toSSet.obj X))).of_injective (incl.map (sSetTopAdj.counit.app X)) ?_
  have := F.weakEquiv n _ (FoundationalLemmas.OmegaExamples.isWeakHomotopyEquiv_counit X)
  exact ((AddCommGrpCat.mono_iff_injective _).1 inferInstance)

end ComplementaryLemmas.MapsOfTheories
