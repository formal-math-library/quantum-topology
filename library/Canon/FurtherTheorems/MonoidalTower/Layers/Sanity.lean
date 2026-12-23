import Canon.Bordism.Higher.Bord
import Canon.Bordism.Higher.BordGamma.Sanity
import Canon.Bordism.Higher.PBordSimplex.Sanity
import Canon.Bordism.Higher.Stable.Sanity
import Canon.HigherCat.Hybrid.Sanity
import Canon.HigherCat.KMonoidal
import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.FurtherTheory.BordismLooping.FoldedCells
import Canon.Lemmas.HigherCat.ChaoticNerveSegal
import Canon.Lemmas.HigherCat.StrictModel
import Canon.FurtherTheorems.MonoidalTower.Layers
import Canon.FurtherTheorems.MonoidalTower.Layers.Witnesses.HybridCompletion

/-!
# Tests for the layers of the tower of bordism categories

* Hybrid completions: a hybrid space is its own, without discrete directions they are the
  completions, and where all directions are discrete they change nothing.  So the nerve of a group,
  which has one object, is its own 1-hybrid completion, but not its completion.  The 2-category with
  one object, the elements of a monoid as 1-morphisms and exactly one 2-morphism between any two of
  them has the point as its 1-hybrid completion.
* Bordisms that are empty over their intervals in the first directions: a circle between two
  intervals is one, the segment over the same intervals is none.  With a single interval in one of
  these directions such a bordism is empty.  With two in each of them these bordisms form, up to
  weak homotopy equivalence, the space of all bordisms cut along the other directions, Theorem 7.4
  of the source.  For bordisms of dimension at most the number of the other directions the emptiness
  is automatic.
* The zeroth layer is the completion of the space of bordisms: for bordisms cut along all their
  directions their `(∞, n)`-category, and for fewer directions the value at `⟨1⟩` of the `Γ`-object.
* The `k`-th layer has essentially a single object, a single morphism, and so on up to a single `(k-1)`-morphism;
  it is weakly equivalent to a `k`-monoidal complete `d`-fold Segal space.  Any map between two
  choices of it under the bordisms is a weak homotopy equivalence at every level.  Two discrete
  points are none.
* For `d = 0` the `k`-morphisms of the `k`-th layer form the space of closed manifolds, so that in
  dimension zero it tells a point from the empty manifold.
-/

namespace FurtherTheorems.MonoidalTower.LayersSanity

universe u

open CategoryTheory Opposite Simplicial HigherCat HigherBord MonoidalCategory
  CartesianMonoidalCategory NUpleSimplicialSpace

variable {n d k : ℕ}

/-! ### Hybrid completions -/

/-- A `k`-hybrid space is its own `k`-hybrid completion. -/
theorem isHybridCompletion_id {X : NUpleSimplicialSpace.{u} (d + k)} (hX : IsHybrid k X) :
    IsHybridCompletion k (𝟙 X) :=
  ⟨⟨hX.1, hX.2.2.2⟩, hX, fun l =>
    (isCompletion_id_iff ((prependFunctor l).op ⋙ X)).2 (isCompleteNFoldSegal_prependFunctor hX l)⟩

/-- Without discrete directions the hybrid completions are the completions. -/
theorem isHybridCompletion_zero_iff {X Y : NUpleSimplicialSpace.{u} d} (c : X ⟶ Y) :
    IsHybridCompletion (d := d) 0 c ↔ IsCompletion c := by
  have e (l : Fin 0 → SimplexCategory) : prependFunctor l = 𝟭 (Fin d → SimplexCategory) :=
    Functor.pi_ext _ _ fun j => prependFunctor_eval_addNat l j
  have h (l : Fin 0 → SimplexCategory) :
      IsCompletion (Functor.whiskerLeft (prependFunctor (d := d) l).op c) ↔ IsCompletion c :=
    (congrArg (fun F : (Fin d → SimplexCategory) ⥤ (Fin d → SimplexCategory) =>
      IsCompletion (Functor.whiskerLeft F.op c)) (e l)).to_iff
  exact ⟨fun hc => (h fun i => i.elim0).1 (hc.2.2 _), fun hc =>
    ⟨⟨hc.1, fun j hj => absurd hj (by omega)⟩, (isHybrid_zero_iff Y).2 hc.2.1, fun l => (h l).2 hc⟩⟩

/-- When all directions are discrete, a hybrid completion is a weak homotopy equivalence at every
level. -/
theorem isWeakEquivalence_app {X Y : NUpleSimplicialSpace.{u} (0 + k)} {c : X ⟶ Y}
    (hc : IsHybridCompletion k c) (K : (Fin (0 + k) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (c.app K) := by
  obtain ⟨l, M, rfl⟩ := exists_eq_prependFunctor_obj K
  obtain rfl := Subsingleton.elim M (zeroIndex 0)
  exact (hc.2.2 l).2.2

/-- The nerve of a non-trivial group, a category with one object, is its own 1-hybrid completion.
Its completion, whose space of objects is the classifying space of the group, is not a 1-hybrid
completion of it. -/
theorem isHybridCompletion_id_nerve_singleObj (G : Type u) [Group G] [Nontrivial G] :
    IsHybridCompletion (d := 0) 1 (𝟙 (discreteSpace.obj (nerve (SingleObj G)))) ∧
      ¬IsHybridCompletion (d := 0) 1 (ofSimplicial.map (isoNerveIncl (SingleObj G))) := by
  refine ⟨isHybridCompletion_id (isHybrid_nerve_singleObj G le_rfl), fun H =>
    not_isHybrid_zero_nerve_singleObj G ((isHybrid_zero_iff _).2 ?_)⟩
  have hc := isCompletion_isoNerveIncl (SingleObj G)
  exact (isCompleteNFoldSegal_iff_of_levelwise _ (fun _ => discrete_kanComplex _)
    (fun _ => hc.2.1.2.1 _) (isWeakEquivalence_app H)).2 hc.2.1

/-- The 2-category with one object, the elements of a monoid as 1-morphisms and exactly one
2-morphism between any two of them has the point as its 1-hybrid completion. -/
theorem isHybridCompletion_chaoticNerve_singleObj (M : Type u) [Monoid M]
    (c : chaoticNerve.obj (nerve (SingleObj M)) ⟶ const 2 (discrete.obj PUnit)) :
    IsHybridCompletion (d := 1) 1 c := by
  let N := nerve (SingleObj M)
  have hN : ∀ x y : N _⦋0⦌, x = y := fun x y => nerveEquiv.injective (Subsingleton.elim _ _)
  refine ⟨⟨chaoticNerve.isNFoldSegal N, fun j hj => ?_⟩, (isHybrid_succ_const_iff _ 0).2
    ⟨discrete_kanComplex _, PUnit, 𝟙 _, isWeakEquivalence_id _⟩, fun l => ?_⟩
  · obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 hj)
    exact (satisfiesSC_iff _ 0).2 fun k => ⟨⟨_, 𝟙 _, isWeakEquivalence_id _⟩,
      chaoticNerve.isEssentiallyConstant_freeze_zero N k⟩
  · let T := N.obj (op (l 0))
    let F : Codiscrete T ⥤ Codiscrete PUnit.{u + 1} := Codiscrete.functorOfFun fun _ => PUnit.unit
    have hF : IsCompletion (discreteSpace.map (nerveMap F)) := (isCompletion_nerveMap_iff F).2
      ⟨(isEquivalence_functorOfFun_iff _).2 fun _ => ⟨(Functor.const _).obj (SingleObj.star M)⟩,
        fun ⟨_⟩ ⟨_⟩ _ _ => ⟨rfl, rfl⟩⟩
    let a : discreteSpace.obj (nerve (Codiscrete T)) ⟶
        (prependFunctor (d := 1) l).op ⋙ chaoticNerve.obj N :=
      { app := fun K => discrete.map (↾fun s => ⟨fun i => (s.obj i).as, fun _ _ => hN _ _⟩)
        naturality := fun K K' f => by
          apply discrete_source_hom_ext
          intro s
          refine Subtype.ext (funext fun i => ?_)
          exact (congrArg (fun ψ : N.obj (op (l 0)) ⟶ N.obj (op (l 0)) => ψ _)
            (N.map_id (op (l 0)))).symm }
    let b : discreteSpace.obj (nerve (Codiscrete PUnit.{u + 1})) ⟶
        (prependFunctor (d := 1) l).op ⋙ const 2 (discrete.obj PUnit) :=
      { app := fun K => discrete.map (↾fun _ => PUnit.unit) }
    refine hF.of_levelwise_square (a := a) (b := b) (NatTrans.ext (funext fun K => ?_))
      (fun K => (isWeakEquivalence_discrete_map_iff _).2 ⟨fun s t h => ?_, fun t => ?_⟩)
      (fun K => (isWeakEquivalence_discrete_map_iff _).2 ⟨fun s t h => ?_, fun t => ?_⟩)
      (fun _ => discrete_kanComplex _) (fun _ => discrete_kanComplex _)
    · apply discrete_source_hom_ext
      intro s
      rfl
    · exact CategoryTheory.Functor.ext
        (fun i => congrArg Codiscrete.mk (congrArg (fun r => r.1 i) h)) fun _ _ _ => rfl
    · exact ⟨Codiscrete.functor fun i => t.1 i, rfl⟩
    · exact CategoryTheory.Functor.ext (fun _ => congrArg Codiscrete.mk rfl) fun _ _ _ => rfl
    · exact ⟨Codiscrete.functor fun _ => PUnit.unit, rfl⟩

/-! ### Bordisms that are empty over their intervals -/

section Empty

variable {K : (Fin (d + k) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The circle between two intervals is empty over them. -/
theorem exists_circle : ∃ p : ((emptyPBord 1 0 1).obj (op fun _ => ⦋1⦌)).obj (op ⦋0⦌),
    PBord.intervals p.1 = PBordSimplex.circle.I ∧ PBord.total p.1 = Total.toInf '' circleSet := by
  refine ⟨⟨⟨(PBordSimplex.circle.I, Total.toInf '' circleSet), 1, PBordSimplex.circle, rfl, rfl⟩,
    ?_⟩, rfl, rfl⟩
  rintro _ ⟨x, hx, rfl⟩ i - j ⟨h1, h2⟩
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  obtain ⟨h3, h4⟩ := circleSet_height hx
  fin_cases j
  · have h2' : x.2.1 0 ≤ 1 / 4 := h2
    linarith
  · have h1' : (3 : ℝ) / 4 ≤ x.2.1 0 := h1
    linarith

/-- The segment over the intervals of that circle is not empty over them. -/
theorem exists_forall_ne : ∃ p : ((PBord 1 1).obj (op fun _ => ⦋1⦌)).obj (op ⦋0⦌),
    PBord.intervals p = PBordSimplex.circle.I ∧
      ∀ q : ((emptyPBord 1 0 1).obj (op fun _ => ⦋1⦌)).obj (op ⦋0⦌), q.1 ≠ p := by
  let x : Total 0 1 0 := (0, fun _ => 1 / 8, ExtSimplex.vertex 0)
  have hx : x.2 ∈ boxFamily PBordSimplex.circle.I :=
    (mem_boxFamily_cupIntervals _).2 ⟨by norm_num [x], by norm_num [x]⟩
  refine ⟨⟨(PBordSimplex.circle.I, _), 0, PBordSimplex.box _, rfl, rfl⟩, rfl, ?_⟩
  rintro ⟨_, hp⟩ rfl
  refine hp x.toInf ⟨x, hx, rfl⟩ 0 zero_lt_one 0 ?_
  show (1 / 8 : ℝ) ∈ Set.Icc (cupIntervals.a 0 _) (cupIntervals.b 0 _)
  rw [cupIntervals_a, cupIntervals_b]
  norm_num

/-- With a single interval in one of the first `k` directions only the empty bordism is left. -/
theorem total_eq_empty (p : ((emptyPBord n d k).obj K).obj L) (i : Fin (d + k)) (hi : (i : ℕ) < k)
    (h : (K.unop i).len = 0) : PBord.total p.1 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => p.2 x hx i hi 0 ?_
  have hb := PBordSanity.subset_box p.1 x hx i
  have e : (0 : Fin ((K.unop i).len + 1)) = Fin.last _ := by ext; simp [h]
  exact ⟨hb.1.le, e ▸ hb.2.le⟩

/-- For `n ≤ d` every bordism cut along `d + k` directions is empty over its intervals in the first
`k` of them: a point over such an interval needs more than `d` dimensions. -/
theorem exists_eq (h : n ≤ d) (p : ((PBord n (d + k)).obj K).obj L) :
    ∃ q : ((emptyPBord n d k).obj K).obj L, q.1 = p := by
  refine ⟨⟨p, fun x hx i hi j hj => ?_⟩, rfl⟩
  obtain ⟨r, σ, hI, hM⟩ := p.2
  obtain ⟨y, hy, rfl⟩ : x ∈ Total.toInf '' σ.M := hM ▸ hx
  have hI' : σ.I i = PBord.intervals p i := congrFun hI i
  have := σ.card_le_of_mem_interval i j y hy (hI' ▸ hj.1) (hI' ▸ hj.2)
  have hc : Fintype.card {m : Fin (d + k) // i ≤ m} = d + k - i := by
    rw [Fintype.card_subtype, ← Fin.card_Ici i]
    congr 1
    ext; simp
  omega

/-- In the other directions nothing is asked: a segment across the square, between the intervals of
the first direction, has points over the intervals of the second. -/
theorem exists_segment : ∃ p : ((emptyPBord 1 1 1).obj (op fun _ => ⦋1⦌)).obj (op ⦋0⦌),
    ∃ x ∈ PBord.total p.1, ∃ j, x.2.1 1 ∈
      Set.Icc ((PBord.intervals p.1 1).a j x.2.2) ((PBord.intervals p.1 1).b j x.2.2) := by
  obtain ⟨σ, hM, hI⟩ := PBordSimplexSanity.exists_segment
  obtain ⟨p, hI', hp⟩ := PBordSanity.exists_of_pBordSimplex (K := op fun _ => ⦋1⦌) (L := op ⦋0⦌) σ
  obtain ⟨q, rfl⟩ := exists_eq (d := 1) (k := 1) le_rfl p
  have h := hI (ExtSimplex.vertex 0)
  let y : Total 0 2 0 := (0, fun _ => 1 / 2, ExtSimplex.vertex 0)
  have hy : y ∈ σ.M := hM ▸ ⟨rfl, by norm_num [y], by norm_num [y]⟩
  have hy' : y.toInf ∈ PBord.total q.1 := hp ▸ ⟨y, hy, rfl⟩
  refine ⟨q, _, hy', 0, ?_⟩
  rw [hI']
  exact ⟨h.1.le.trans (by norm_num [y, Total.toInf]),
    le_trans (by norm_num [y, Total.toInf]) h.2.ge⟩

/-- The bordisms with a single interval in one of the first `k` directions form a contractible
space, that of their intervals. -/
theorem isWeakEquivalence_toUnit_emptyPBord (i : Fin (d + k)) (hi : (i : ℕ) < k)
    (h : (K.unop i).len = 0) : IsWeakEquivalence (toUnit ((emptyPBord n d k).obj K)) := by
  let s : (emptyPBord n d k).obj K ⟶ (IntN (d + k)).obj K :=
    { app := fun L => TypeCat.ofHom fun p => p.1.1.1
      naturality := fun L L' f => by
        ext p : 3
        rfl }
  let r : (IntN (d + k)).obj K ⟶ (emptyPBord n d k).obj K :=
    { app := fun L => TypeCat.ofHom fun I =>
        ⟨⟨(I, ∅), 0, PBordSimplex.empty 0 n I, rfl, Set.image_empty _⟩, fun _ hx => absurd hx id⟩
      naturality := fun L L' f => by
        ext I : 3
        exact Subtype.ext (Subtype.ext (Prod.ext rfl rfl)) }
  refine isWeakEquivalence_toUnit_of_retract s r ?_ (IntN.isWeakEquivalence_toUnit _ K)
  ext L p
  exact Subtype.ext (PBord.ext rfl (total_eq_empty p i hi h).symm)

/-- With two intervals in each of the first `k` directions they form, up to weak homotopy
equivalence, the space of all bordisms cut along the other directions: these are held at height `0`
in the first ones. -/
theorem exists_isWeakEquivalence_loopIndex (n k : ℕ) (K : Fin d → SimplexCategory) :
    ∃ f : (PBord n d).obj (op K) ⟶ (emptyPBord n d k).obj (op (loopIndex k K)),
      IsWeakEquivalence f ∧ ∀ (L : SimplexCategoryᵒᵖ) (p : ((PBord n d).obj (op K)).obj L),
        PBord.total (f.app L p).1 = FurtherTheory.atHeightZero k '' PBord.total p := by
  let b : ((FurtherTheory.emptyCells n d k).obj (1 : ℕ)).obj (op K) ⟶
      (emptyPBord n d k).obj (op (loopIndex k K)) :=
    { app := fun L => TypeCat.ofHom fun p => ⟨(PBordGamma.entry 0 (op (loopIndex k K))).app L p.1,
        fun x hx i hi j => FurtherTheory.avoidsNew_emptyCells p 0 x hx i hi j⟩ }
  have ha : IsIso (PBordGamma.single (n := n) (op K)) :=
    ⟨PBordGamma.entry 0 (op K), PBordGamma.single_entry _, by
      ext L p
      exact PBordGamma.ext rfl (funext fun β => by rw [Subsingleton.elim β 0]; rfl)⟩
  have hb : ∀ L, IsIso (b.app L) := fun L => (isIso_iff_bijective _).2
    ⟨fun p q h => by
      have h' := congrArg Subtype.val h
      exact Subtype.ext (PBordGamma.ext (congrArg PBord.intervals h') (funext fun β => by
        rw [Subsingleton.elim β 0]
        exact congrArg PBord.total h')),
    fun q => ⟨⟨(PBordGamma.single _).app L q.1, (PBordGamma.hasEmptyBoundary_iff _).2
      fun i hi j _ x hx h => q.2 x hx i hi j ⟨h.1.le, h.2.le⟩⟩, rfl⟩⟩
  have := NatIso.isIso_of_isIso_app b
  exact ⟨PBordGamma.single (op K) ≫ ((FurtherTheory.heightCells n d k).app (1 : ℕ)).app (op K) ≫ b,
    (isWeakEquivalence_of_isIso (PBordGamma.single (n := n) (op K))).comp
      ((FurtherTheory.isWeakEquivalence_heightCells n d k 1 (op K)).comp
        (isWeakEquivalence_of_isIso b)), fun L p => rfl⟩

/-- Without a first direction these are all bordisms. -/
def emptyPBordZeroIso (n d : ℕ) : emptyPBord n d 0 ≅ PBord n d :=
  NatIso.ofComponents (fun K => NatIso.ofComponents (fun L => Equiv.toIso
    ⟨fun p => p.1, fun p => ⟨p, fun _ _ i hi => absurd hi (by omega)⟩, fun _ => rfl, fun _ => rfl⟩)
    fun _ => rfl) fun _ => rfl

end Empty

/-! ### Layers -/

/-- For bordisms cut along as many directions as they have dimensions the zeroth layer is the
`(∞, n)`-category of bordisms. -/
theorem exists_bordLayer_zero_iff (Y : NUpleSimplicialSpace.{0} n) :
    (∃ X : BordLayer n n 0, X.obj = Y) ↔ ∃ B : Bord n, B.obj = Y := by
  constructor
  · rintro ⟨⟨Y, i, P, j, c, rfl, hj, hc⟩, rfl⟩
    exact ⟨⟨Y, _, P, (emptyPBordZeroIso n n).inv ≫ j, c, rfl, fun K =>
      (isWeakEquivalence_of_isIso ((emptyPBordZeroIso n n).inv.app K)).comp (hj K),
      (isHybridCompletion_zero_iff c).1 hc⟩, rfl⟩
  · rintro ⟨⟨Y, i, P, j, c, rfl, hj, hc⟩, rfl⟩
    exact ⟨⟨Y, _, P, (emptyPBordZeroIso n n).hom ≫ j, c, rfl, fun K =>
      (isWeakEquivalence_of_isIso ((emptyPBordZeroIso n n).hom.app K)).comp (hj K),
      (isHybridCompletion_zero_iff c).2 hc⟩, rfl⟩

/-- The value at `⟨1⟩` of the `Γ`-object of a bordism category is a zeroth layer. -/
theorem exists_obj_eq (B : BordGamma n d) : ∃ X : BordLayer n d 0, X.obj = B.obj.obj (1 : ℕ) := by
  obtain ⟨φ, Q, q, i, -, -, hq, hi⟩ := BordGammaSanity.exists_isCompletion_pBord B
  exact ⟨⟨_, ((emptyPBordZeroIso n d).hom ≫ q) ≫ i, Q, (emptyPBordZeroIso n d).hom ≫ q, i, rfl,
    fun K => (isWeakEquivalence_of_isIso ((emptyPBordZeroIso n d).hom.app K)).comp (hq K),
    (isHybridCompletion_zero_iff i).2 hi⟩, rfl⟩

/-- Cut along no direction, a zeroth layer exists. -/
theorem nonempty_zero_zero (n : ℕ) : Nonempty (BordLayer n 0 0) :=
  let ⟨B⟩ := BordGammaSanity.nonempty_zero n
  let ⟨X, _⟩ := exists_obj_eq B
  ⟨X⟩

/-- The `k`-th layer has essentially a single object, a single morphism, and so forth, up to a single
`(k-1)`-morphism. -/
theorem isWeakEquivalence_toUnit_obj {K : (Fin (d + k) → SimplexCategory)ᵒᵖ} (X : BordLayer n d k)
    (i : Fin (d + k)) (hi : (i : ℕ) < k) (h : (K.unop i).len = 0) :
    IsWeakEquivalence (toUnit (X.obj.obj K)) := by
  obtain ⟨Y, -, P, j, c, rfl, hj, hc⟩ := X
  obtain ⟨l, M, rfl⟩ := exists_eq_prependFunctor_obj K
  have hl (M' : Fin d → SimplexCategory) : (((prependFunctor l).obj M') i).len = 0 := by
    rw [prependFunctor_obj_of_lt l M' hi]
    exact (prependFunctor_obj_of_lt l M hi) ▸ h
  have hw := hc.isWeakEquivalence_comp_app hj l (Q := NUpleSimplicialSpace.const d (𝟙_ SSet.{0}))
    (i := { app := fun _ => toUnit _ })
    (fun K' => isWeakEquivalence_toUnit_emptyPBord i hi (hl K'.unop))
    (isCompleteNFoldSegal_const_of_kanComplex d _) M
  refine hw.of_comp_left ?_
  rw [comp_toUnit]
  exact isWeakEquivalence_toUnit_emptyPBord i hi (hl M)

/-- The `k`-th layer is, up to weak homotopy equivalences at every level, a `k`-monoidal complete
`d`-fold Segal space. -/
theorem exists_isKMonoidal (X : BordLayer n d k) :
    ∃ (T : NUpleSimplicialSpace.{0} (d + k)) (φ : X.obj ⟶ T),
      (∀ K, IsWeakEquivalence (φ.app K)) ∧ IsKMonoidal k 0 T := by
  refine exists_isKMonoidal_of_isHybrid ?_ fun m hm i hi K =>
    isWeakEquivalence_toUnit_obj X i (by omega) (freezeFunctor_len_self i (fun _ => ⦋1⦌) K)
  obtain ⟨P, j, c, -, -, hc⟩ := X.isCompletion
  rw [Nat.zero_add]
  exact hc.2.1

/-- A map between two choices of the `k`-th layer that commutes with the maps from the bordisms is a
weak homotopy equivalence at every level. -/
theorem isWeakEquivalence_app_of_incl_comp_eq {X X' : BordLayer n d k} {h : X.obj ⟶ X'.obj}
    (w : X.incl ≫ h = X'.incl) (K : (Fin (d + k) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (h.app K) := by
  obtain ⟨Y, i, P, j, c, rfl, hj, hc⟩ := X
  obtain ⟨Y', i', P', j', c', rfl, hj', hc'⟩ := X'
  exact hc.isWeakEquivalence_app_of_comp_eq hc' hj hj' w K

/-- Two discrete points are no layer with a discrete direction. -/
theorem not_exists_obj_eq_const_bool (n d k : ℕ) :
    ¬∃ X : BordLayer n d (k + 1), X.obj = const (d + (k + 1)) (discrete.obj Bool) := by
  rintro ⟨X, hX⟩
  have h := isWeakEquivalence_toUnit_obj (K := op (zeroIndex _)) X ⟨0, by omega⟩ (by simp) rfl
  rw [hX] at h
  obtain ⟨u⟩ := (isWeakEquivalence_toUnit_discrete_iff Bool).1 h
  exact Bool.false_ne_true ((u.uniq _).trans (u.uniq _).symm)

/-- For `d = 0` the `k`-morphisms of the `k`-th layer form the space of closed manifolds. -/
theorem exists_isWeakEquivalence_obj (X : BordLayer n 0 k) :
    ∃ f : (PBord n 0).obj (op (zeroIndex 0)) ⟶ X.obj.obj (op (loopIndex k (zeroIndex 0))),
      IsWeakEquivalence f := by
  obtain ⟨f, hf, -⟩ := exists_isWeakEquivalence_loopIndex n k (zeroIndex 0)
  obtain ⟨Y, i, P, j, c, rfl, hj, hc⟩ := X
  exact ⟨f ≫ (j ≫ c).app _, hf.comp ((hj _).comp (isWeakEquivalence_app hc _))⟩

/-- In dimension zero a point and the empty manifold lie in different path components of the space
of `k`-morphisms of the `k`-th layer. -/
theorem nontrivial_π₀ (X : BordLayer 0 0 k) :
    Nontrivial (SSet.π₀ (X.obj.obj (op (loopIndex k (zeroIndex 0))))) := by
  obtain ⟨f, hf⟩ := exists_isWeakEquivalence_obj X
  exact ⟨_, _, hf.bijective_mapπ₀.1.ne (PBord.mk_ne_mk_of_total_eq_empty
    (PBord.total_emptyVertex 0 0 (op (zeroIndex 0)))
    (PBord.total_boxVertex_zero_nonempty fun i => i.elim0))⟩

end FurtherTheorems.MonoidalTower.LayersSanity
