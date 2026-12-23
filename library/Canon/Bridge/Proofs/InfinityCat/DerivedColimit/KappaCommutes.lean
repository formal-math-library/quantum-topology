import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.SmallCones
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.CochainShiftMaps
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.HomotopyPresentable
import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement
import Canon.Lemmas.InfinityCat.DerivedCategory.SmallPieces
import Canon.Lemmas.InfinityCat.DerivedColimit.DiagramComplex
import Canon.Lemmas.InfinityCat.SmallSubcomplexes

/-!
# Homology out of small complexes commutes with filtered colimits

Let `T` be a universal apex of a diagram of fibrant complexes on a small `κ`-filtered
quasicategory `K`, and `T ⟶ R` a quasi-isomorphism into a fibrant complex.  For a suitable
regular `κ` the homology of the complex of morphisms from a given complex into `R` comes from
the values of the diagram, and a class vanishes in `R` only if it vanishes along an edge.

The apex is the colimit of the apexes on the small simplicial subsets, and each of them lies
under a cone with vertex a value of the diagram.

## Main results

* `InfinityCat.exists_cardinal_homologyCommutes`
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet
open CochainComplex.HomComplex

noncomputable section

namespace InfinityCat

open EnrichedDGCategory DGNerve DGNerve.Simplex SmallPieces

variable {A : Type u} [Category.{v} A] [Abelian A] {K : SSet.{max u v}}
  {q : K ⟶ dgNerve ℤ (ChainComplex A ℤ)} {T : ChainComplex A ℤ}

/-- The leg at a vertex is a cycle. -/
theorem DGNerve.TopCocone.δ_vertexLeg (c : TopCocone q T) (k : K _⦋0⦌) :
    δ 0 1 (c.vertexLeg k : Cochain (reindexUp A ((q.app (op ⦋0⦌) k).obj 0)) (reindexUp A T) 0) =
      0 := by
  have h : ∀ (U : ChainComplex A ℤ) (hU : (c.simplex k).obj 0 = U)
      (z : (hom (k := ℤ) U T).X (0 : ℤ)), HEq z (c.leg k) →
        ((hom (k := ℤ) U T).d 0 (-1)).hom z = 0 := by
    rintro _ rfl z hz
    obtain rfl := eq_of_heq hz
    have key : ∀ (V : ChainComplex A ℤ) (hV : (c.simplex k).obj (Fin.last 1) = V),
        ((hom (k := ℤ) ((c.simplex k).obj 0) V).d 0 (-1)).hom
          ((c.simplex k).valueAt 0 rfl hV (midChain 0)) = 0 := by
      rintro _ rfl
      exact (congrArg _ (rawValue_eq _ (isChain_midChain 0))).trans
        ((c.simplex k).d_f_zero' _ _ _ _)
    exact key T (c.last k)
  exact h _ (c.obj_zero k) _ (c.vertexLeg_heq k)

section Cone

variable {L : K.Subcomplex} {k : K _⦋0⦌} {cone : ∀ a, L.obj (op ⦋a⦌) → K _⦋a + 1⦌}
  (hbase : ∀ a x, K.δ (Fin.last (a + 1)) (cone a x) = x.1)
  (htop : ∀ a x,
    K.map (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ (Fin.last (a + 1))).op (cone a x) = k)
  (hnat : ∀ {a b : ℕ} (f : Fin (b + 1) →o Fin (a + 1)) (x : L.obj (op ⦋a⦌)),
    cone b ⟨K.map (X := op ⦋a⦌) (Y := op ⦋b⦌) (SimplexCategory.mkHom f).op x.1,
        L.map (U := op ⦋a⦌) (V := op ⦋b⦌) (SimplexCategory.mkHom f).op x.2⟩ =
      K.map (X := op ⦋a + 1⦌) (Y := op ⦋b + 1⦌)
        (SimplexCategory.mkHom (extendLast f)).op (cone a x))

variable (q)

include htop hbase hnat in
/-- A cone on a piece gives a cocone with the value at its vertex as apex. -/
theorem exists_topCocone_of_cone :
    ∃ c' : TopCocone (L.ι ≫ q) ((q.app (op ⦋0⦌) k).obj 0),
      ∀ (a : ℕ) (x : L.obj (op ⦋a⦌)), c'.simplex x = q.app (op ⦋a + 1⦌) (cone a x) := by
  refine ⟨{
    simplex := fun {a} x => q.app (op ⦋a + 1⦌) (cone a x)
    last := fun {a} x => ?_
    map_castSucc := fun {a} x => ?_
    map_extendLast := fun {a b} f x => ?_ }, fun a x => rfl⟩
  · rw [← htop a x, NatTrans.naturality_apply q]
    rfl
  · show _ = q.app (op ⦋a⦌) x.1
    rw [← hbase a x]
    refine Eq.trans ?_ (NatTrans.naturality_apply q (SimplexCategory.δ (Fin.last (a + 1))).op
      (cone a x)).symm
    exact congrArg (Simplex.map (q.app (op ⦋a + 1⦌) (cone a x) : Simplex ℤ _ (a + 1)))
      (OrderHom.ext _ _ (funext fun i => (Fin.succAbove_last_apply i).symm))
  · exact ((congrArg (q.app (op ⦋b + 1⦌)) (hnat f x)).trans (NatTrans.naturality_apply q
      (SimplexCategory.mkHom (extendLast f)).op (cone a x))).symm

variable {q}

include htop hbase hnat in
/-- A cone on a piece factors the map of the piece to the whole through a value of the diagram, up
to homotopy. -/
theorem exists_homotopy_of_cone {c : TopCocone q T} {TL : ChainComplex A ℤ}
    {cL : TopCocone (L.ι ≫ q) TL} (hcL : cL.IsUniversal Set.univ)
    {incl : reindexUp A TL ⟶ reindexUp A T}
    (hincl : ∀ (a : ℕ) (x : (L : SSet.{max u v}) _⦋a⦌),
      post incl (cL.vertexLeg x) = c.vertexLeg x.1) :
    ∃ (c' : TopCocone (L.ι ≫ q) ((q.app (op ⦋0⦌) k).obj 0))
      (ψ : reindexUp A TL ⟶ reindexUp A ((q.app (op ⦋0⦌) k).obj 0))
      (lk : reindexUp A ((q.app (op ⦋0⦌) k).obj 0) ⟶ reindexUp A T),
      (∀ (a : ℕ) (x : (L : SSet.{max u v}) _⦋a⦌),
        c'.simplex x = q.app (op ⦋a + 1⦌) (cone a x)) ∧
      (∀ (a : ℕ) (x : (L : SSet.{max u v}) _⦋a⦌),
        post ψ (cL.vertexLeg x) = c'.vertexLeg x) ∧
      (Cochain.ofHom lk : Cochain _ _ 0) = c.vertexLeg k ∧
      Nonempty (Homotopy incl (ψ ≫ lk)) := by
  obtain ⟨c', hc'⟩ := exists_topCocone_of_cone q hbase htop hnat
  obtain ⟨ψ, hψ⟩ := exists_map hcL c'
  let lk := Cocycle.homOf (Cocycle.mk _ 1 rfl (c.δ_vertexLeg k))
  have hlk : (Cochain.ofHom lk : Cochain _ _ 0) = c.vertexLeg k :=
    Cocycle.cochain_ofHom_homOf_eq_coe _
  refine ⟨c', ψ, lk, hc', hψ, hlk, ?_⟩
  have conv : ∀ {V : ChainComplex A ℤ} (φ : reindexUp A TL ⟶ reindexUp A V)
      (cV : TopCocone (L.ι ≫ q) V) (a : ℕ) (x : (L : SSet.{max u v}) _⦋a⦌),
      post φ (cL.vertexLeg x) = cV.vertexLeg x →
        HEq (comp (k := ℤ) 0 a a (zero_add _) (Cochain.ofHom φ : Cochain _ _ 0) (cL.leg x))
          (cV.leg x) := fun φ cV a x h =>
    (comp_heq (cL.obj_zero x) rfl rfl rfl rfl _ _ HEq.rfl (cL.vertexLeg_heq x).symm).trans
      ((heq_of_eq h).trans (cV.vertexLeg_heq x))
  have hl : ∀ (a : ℕ) (x : (L : SSet.{max u v}) _⦋a⦌),
      (c.simplex (cone a x)).map (joinLeft a 1) = (L.ι ≫ q).app (op ⦋a⦌) x := fun a x => by
    show (c.simplex (cone a x) : Simplex ℤ _ (a + 1 + 1)).map _ = q.app (op ⦋a⦌) x.1
    rw [← hbase a x]
    refine Eq.trans ?_ (NatTrans.naturality_apply q (SimplexCategory.δ (Fin.last (a + 1))).op
      (cone a x)).symm
    refine Eq.trans ?_ (congrArg
      (fun y : Simplex ℤ _ (a + 1) =>
        y.map (SimplexCategory.δ (Fin.last (a + 1))).toOrderHom) (c.map_castSucc (cone a x)))
    rw [map_map]
    refine congrArg _ (OrderHom.ext _ _ (funext fun i => Fin.ext ?_))
    exact (congrArg Fin.val (Fin.succAbove_last_apply i)).symm
  have hr : ∀ (a : ℕ) (x : (L : SSet.{max u v}) _⦋a⦌),
      (c.simplex (cone a x)).map (joinRight a 1) = c.simplex k := fun a x => by
    refine Eq.trans ?_ (congrArg c.simplex (htop a x))
    refine Eq.trans ?_ (c.map_extendLast (OrderHom.const (Fin (0 + 1)) (Fin.last (a + 1)))
      (cone a x))
    refine congrArg _ (OrderHom.ext _ _ (funext fun i => ?_))
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact (extendLast_last _).symm ▸ Fin.ext rfl
    · obtain rfl := Fin.fin_one_eq_zero i
      exact (extendLast_castSucc _ _).symm ▸ Fin.ext rfl
  have hn : ∀ {a b : ℕ} (f : Fin (b + 1) →o Fin (a + 1)) (x : (L : SSet.{max u v}) _⦋a⦌),
      c.simplex (cone b ((L : SSet.{max u v}).map (X := op ⦋a⦌) (Y := op ⦋b⦌)
        (SimplexCategory.mkHom f).op x)) =
      (c.simplex (cone a x)).map (joinHom (n := 1) f OrderHom.id) := fun {a b} f x => by
    refine Eq.trans (congrArg c.simplex (hnat f x)) ?_
    refine (c.map_extendLast (extendLast f) (cone a x)).symm.trans
      (congrArg _ (OrderHom.ext _ _ (funext fun i => ?_)))
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine (extendLast_last _).trans (Eq.symm ?_)
      refine ((dif_neg (by simp)).trans ?_)
      exact Fin.ext (by simp [joinRight]; rfl)
    · rw [extendLast_castSucc]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [extendLast_last]
        refine Eq.symm ((dif_neg (by simp)).trans ?_)
        exact Fin.ext (by simp [joinRight]; rfl)
      · rw [extendLast_castSucc]
        refine Eq.symm ((dif_pos i.isLt).trans ?_)
        exact Fin.ext rfl
  have h₁ : ∀ (a : ℕ) (x : (L : SSet.{max u v}) _⦋a⦌), (c.simplex (cone a x)).map
      (joinHom OrderHom.id (OrderHom.const (Fin (0 + 1)) (0 : Fin (1 + 1)))) = c'.simplex x :=
    fun a x => by
    refine Eq.trans ?_ (hc' a x).symm
    refine Eq.trans ?_ (c.map_castSucc (cone a x))
    refine congrArg _ (OrderHom.ext _ _ (funext fun i => ?_))
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact (dif_neg (by simp)).trans (Fin.ext (by simp [joinRight]; rfl))
    · exact (dif_pos i.isLt).trans (Fin.ext rfl)
  have h₂ : ∀ (a : ℕ) (x : (L : SSet.{max u v}) _⦋a⦌), (c.simplex (cone a x)).map
      (joinHom OrderHom.id (OrderHom.const (Fin (0 + 1)) (1 : Fin (1 + 1)))) =
        (c.restrict L.ι).simplex x := fun a x => by
    show _ = c.simplex x.1
    refine Eq.trans ?_ (congrArg c.simplex (hbase a x))
    refine Eq.trans ?_ (c.map_extendLast (SimplexCategory.δ (Fin.last (a + 1))).toOrderHom
      (cone a x))
    refine congrArg _ (OrderHom.ext _ _ (funext fun i => ?_))
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact ((dif_neg (by simp)).trans (Fin.ext (by simp [joinRight]; rfl))).trans
        (extendLast_last _).symm
    · refine ((dif_pos i.isLt).trans (Fin.ext ?_)).trans (extendLast_castSucc _ _).symm
      exact (congrArg Fin.val (Fin.succAbove_last_apply i)).symm
  obtain ⟨H, hH⟩ := hcL.exists_d_eq_comp_sub c' (c.restrict L.ι) (Set.mem_univ _) (Set.mem_univ _)
    (c.simplex k) (c.obj_zero k) (c.last k) (fun a x => c.simplex (cone a x))
    hl hr hn h₁ h₂
    (fun a x => conv ψ c' a x (hψ a x))
    (φ' := (Cochain.ofHom incl : Cochain _ _ 0)) fun a x => conv incl (c.restrict L.ι) a x
      ((hincl a x).trans (eq_of_heq ((c.vertexLeg_heq _).trans
        ((c.restrict L.ι).vertexLeg_heq x).symm)))
  let H' : Cochain (reindexUp A TL) (reindexUp A T) (-1) := H
  refine ⟨(Cochain.equivHomotopy incl (ψ ≫ lk)).symm ⟨-H', ?_⟩⟩
  have hval : ((c.simplex k).valueAt 0 (c.obj_zero k) (c.last k) Fin.elim0 :
      (hom (k := ℤ) ((q.app (op ⦋0⦌) k).obj 0) T).X ((0 : ℕ) : ℤ)) = c.vertexLeg k :=
    eq_of_heq ((valueAt_heq _ _ _ _).trans ((rawValue_heq rfl rfl rfl rfl fun t => t.elim0).trans
      ((valueAt_heq _ _ _ _).symm.trans (c.vertexLeg_heq k).symm)))
  rw [hval] at hH
  have e : δ (-1) 0 H' =
      (Cochain.ofHom ψ).comp (Cochain.ofHom lk) (add_zero 0) - Cochain.ofHom incl := by
    rw [hlk]
    exact hH
  rw [δ_neg, e, Cochain.ofHom_comp, neg_sub, sub_add_cancel]

end Cone

variable [HasDerivedCategory A]

/-- A cone gives a factorisation in the derived category. -/
theorem exists_Q_map_eq_of_cone [IsGrothendieckAbelian.{w} A] {κ : Cardinal.{w}}
    (hK : SSet.IsCardinalFiltered.{w} κ K) {L : K.Subcomplex}
    (hL : HasCardinalLT (Σ n, (L : SSet.{max u v}).nonDegenerate n) κ)
    {c : TopCocone q T} {TL : ChainComplex A ℤ}
    {cL : TopCocone (L.ι ≫ q) TL} (hcL : cL.IsUniversal Set.univ)
    {incl : reindexUp A TL ⟶ reindexUp A T}
    (hincl : ∀ (a : ℕ) (x : (L : SSet.{max u v}) _⦋a⦌),
      post incl (cL.vertexLeg x) = c.vertexLeg x.1) :
    ∃ (k : K _⦋0⦌) (ψ : reindexUp A TL ⟶ reindexUp A ((q.app (op ⦋0⦌) k).obj 0))
      (lk : reindexUp A ((q.app (op ⦋0⦌) k).obj 0) ⟶ reindexUp A T),
      (Cochain.ofHom lk : Cochain _ _ 0) = c.vertexLeg k ∧
      DerivedCategory.Q.map incl = DerivedCategory.Q.map ψ ≫ DerivedCategory.Q.map lk ∧
      ∀ x : (L : SSet.{max u v}) _⦋0⦌, ∃ (l : SSet.Edge x.1 k) (h₀ : _) (h₁ : _),
        post ψ (cL.vertexLeg x) = (q.app (op ⦋1⦌) l.edge).valueAt 0 (i := 0) (j := 1)
          (U := (q.app (op ⦋0⦌) x.1).obj 0) (V := (q.app (op ⦋0⦌) k).obj 0) h₀ h₁ Fin.elim0 := by
  obtain ⟨k, cone, hbase, htop, hnat⟩ := exists_cone_of_isCardinalFiltered hK L hL
  obtain ⟨c', ψ, lk, hc', hψ, hlk, ⟨h⟩⟩ := exists_homotopy_of_cone hbase htop hnat hcL hincl
  refine ⟨k, ψ, lk, hlk, ?_, fun x => ?_⟩
  · rw [← Functor.map_comp]
    exact DerivedCategory.Q_map_eq_of_homotopy A h
  · refine ⟨SSet.Edge.mk (cone 0 x) (hbase 0 x) ?_,
      (congrFun (congrArg Simplex.obj (hc' 0 x)) 0).symm.trans (c'.obj_zero x),
      (congrFun (congrArg Simplex.obj (hc' 0 x)) 1).symm.trans (c'.last x), ?_⟩
    · refine Eq.trans ?_ (htop 0 x)
      show K.δ (0 : Fin 2) _ = _
      rw [SimplicialObject.δ, SimplexCategory.δ_zero_eq_const]
      rfl
    · exact (hψ 0 x).trans (eq_of_heq ((c'.vertexLeg_heq x).trans ((valueAt_heq _ _ _ _).trans
        ((rawValue_heq (hc' 0 x) rfl rfl rfl fun t => t.elim0).trans
          (valueAt_heq _ _ _ _).symm))))

variable (q) in
omit [HasDerivedCategory A] in
/-- The small simplicial subsets of a small simplicial set form a `κ`-filtered family covering it,
with universal apexes of the restricted diagrams. -/
theorem exists_pieces [IsGrothendieckAbelian.{w} A] (hK : ∀ n, Small.{w} (K.obj n))
    {κ : Cardinal.{w}} [hκ : Fact κ.IsRegular] :
    ∃ (J : Type w) (_ : Preorder J) (L : J → K.Subcomplex),
      Monotone L ∧ CategoryTheory.IsCardinalFiltered J κ ∧
      (∀ j, HasCardinalLT (Σ n, (L j : SSet.{max u v}).nonDegenerate n) κ) ∧
      (∀ (a : ℕ) (x : K _⦋a⦌), ∃ j, x ∈ (L j).obj (op ⦋a⦌)) ∧
      ∀ j, ∃ (TL : ChainComplex A ℤ) (cL : TopCocone ((L j).ι ≫ q) TL),
        cL.IsUniversal Set.univ := by
  let S := {L : K.Subcomplex // HasCardinalLT (Σ n, (L : SSet.{max u v}).nonDegenerate n) κ}
  have : Small.{w} K.Subcomplex := small_subcomplexes hK
  have : Small.{w} S := small_of_injective Subtype.val_injective
  let e : Shrink.{w} S ≃ S := (equivShrink S).symm
  let P : Preorder (Shrink.{w} S) := Preorder.lift e
  refine ⟨Shrink.{w} S, P, fun j => (e j).1, fun _ _ h => h, ?_, fun j => (e j).2,
    fun a x => ?_, fun j => ?_⟩
  · refine isCardinalFiltered_preorder _ κ fun I s hI => ?_
    refine ⟨e.symm ⟨⨆ i, (e (s i)).1, hasCardinalLT_nonDegenerate_iSup hκ.out
      ((hasCardinalLT_iff_cardinal_mk_lt I κ).2 hI) _ fun i => (e (s i)).2⟩, fun i => ?_⟩
    show (e (s i)).1 ≤ (e (e.symm _)).1
    rw [e.apply_symm_apply]
    exact le_iSup (fun i => (e (s i)).1) i
  · refine ⟨e.symm ⟨_, hasCardinalLT_nonDegenerate_ofSimplex hκ.out x⟩, ?_⟩
    show x ∈ (e (e.symm _)).1.obj _
    rw [e.apply_symm_apply]
    exact Subcomplex.mem_ofSimplex_obj x
  · have : ∀ n, Small.{w} (((e j).1 : SSet.{max u v}).nonDegenerate n) := fun n =>
      have := hK (op ⦋n⦌)
      small_of_injective (f := fun x => (x.1.1 : K _⦋n⦌))
        fun _ _ h => Subtype.ext (Subtype.ext h)
    have : HasCoproductsOfShape (Σ a : ℕ, ((e j).1 : SSet.{max u v}).nonDegenerate a) A :=
      hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{w} _).symm)
    obtain ⟨c, hc, -⟩ := DiagramComplex.exists_isUniversal ((e j).1.ι ≫ q)
    exact ⟨_, c, hc⟩

omit [HasDerivedCategory A] in
/-- The pieces with a colimit cocone in complexes. -/
theorem exists_pieceColimit [IsGrothendieckAbelian.{w} A] {κ : Cardinal.{w}} [Fact κ.IsRegular]
    (hK : ∀ n, Small.{w} (K.obj n)) {c : TopCocone q T} (hc : c.IsUniversal Set.univ) :
    ∃ (J : Type w) (_ : Preorder J) (L : J → K.Subcomplex) (hL : Monotone L)
      (TL : J → ChainComplex A ℤ) (cL : ∀ j, TopCocone ((L j).ι ≫ q) (TL j))
      (hcL : ∀ j, (cL j).IsUniversal Set.univ),
      (∀ j, HasCardinalLT (Σ n, (L j : SSet.{max u v}).nonDegenerate n) κ) ∧
      (∀ (a : ℕ) (x : K _⦋a⦌), ∃ j, x ∈ (L j).obj (op ⦋a⦌)) ∧
      CategoryTheory.IsCardinalFiltered J κ ∧
      Nonempty (IsColimit (pieceCocone c hL hcL)) := by
  obtain ⟨J, _, L, hL, hJ, hLκ, hcover, hpieces⟩ := exists_pieces q hK (κ := κ)
  choose TL cL hcL using hpieces
  have := isFiltered_of_isCardinalFiltered J κ
  have : IsDirectedOrder J := ⟨fun a b => ⟨IsFiltered.max a b,
    leOfHom (IsFiltered.leftToMax a b), leOfHom (IsFiltered.rightToMax a b)⟩⟩
  exact ⟨J, _, L, hL, TL, cL, hcL, hLκ, hcover, hJ,
    nonempty_isColimit_pieceCocone hL hcL hc hcover⟩

/-- Homology of the complex of morphisms out of a presentable complex into a fibrant replacement
of a universal apex comes from the values of the diagram. -/
theorem exists_cycle_homologous [IsGrothendieckAbelian.{w} A] {κ : Cardinal.{w}}
    [Fact κ.IsRegular]
    (hκ : ∀ ⦃X Y : CochainComplex A ℤ⦄ (i : X ⟶ Y),
      CochainComplex.generatingTrivialCofibrations.{w} A i →
        IsCardinalPresentable X κ ∧ IsCardinalPresentable Y κ)
    (hKs : ∀ n, Small.{w} (K.obj n)) (hK : SSet.IsCardinalFiltered.{w} κ K)
    (hq : ∀ k : K _⦋0⦌, IsFibrantComplex A ((q.app (op ⦋0⦌) k).obj 0))
    {c : TopCocone q T} (hc : c.IsUniversal Set.univ) {R : ChainComplex A ℤ}
    (hR : IsFibrantComplex A R) (e : reindexUp A T ⟶ reindexUp A R) [QuasiIso e]
    {S : ChainComplex A ℤ} {d : ℤ} [IsCardinalPresentable ((reindexUp A S)⟦d⟧) κ]
    [IsCardinalPresentable (CochainComplex.mappingCone (𝟙 ((reindexUp A S)⟦d⟧))) κ]
    (t : (hom (k := ℤ) S R).X d) (ht : ∀ p, ((hom (k := ℤ) S R).d d p).hom t = 0) :
    ∃ (k : K _⦋0⦌) (z : (hom (k := ℤ) S ((q.app (op ⦋0⦌) k).obj 0)).X d),
      (∀ p, ((hom (k := ℤ) S ((q.app (op ⦋0⦌) k).obj 0)).d d p).hom z = 0) ∧
      ∃ w : (hom (k := ℤ) S R).X (d + 1), ((hom (k := ℤ) S R).d (d + 1) d).hom w =
        t - comp (k := ℤ) 0 d d (zero_add d) (comp (k := ℤ) 0 0 0 (add_zero 0)
          (Cochain.ofHom e : Cochain _ _ 0) (c.vertexLeg k)) z := by
  have := ((isFibrantComplex_iff_isKInjective R).1 hR).1
  have : IsIso (DerivedCategory.Q.map e) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso A e).2 inferInstance
  obtain ⟨J, _, L, hL, TL, cL, hcL, hLκ, -, hJ, ⟨hcol⟩⟩ := exists_pieceColimit hKs hc (κ := κ)
  obtain ⟨φ, hφ⟩ := Cochain.exists_ofHom_eq_leftShift
    (t : Cochain (reindexUp A S) (reindexUp A R) (-d)) (by
      have := ht (d - 1)
      rw [show -d + 1 = -(d - 1) by omega]
      exact this)
  let x : DerivedCategory.Q.obj ((reindexUp A S)⟦d⟧) ⟶
      DerivedCategory.Q.obj (reindexUp A T) :=
    DerivedCategory.Q.map φ ≫ inv (DerivedCategory.Q.map e)
  obtain ⟨j, y₀, hy₀⟩ := (CochainComplex.homCommutes_Q_of_isColimit hκ hcol
    ((reindexUp A S)⟦d⟧)).1 x
  let y : DerivedCategory.Q.obj ((reindexUp A S)⟦d⟧) ⟶
    DerivedCategory.Q.obj (reindexUp A (TL j)) := y₀
  have hy : y ≫ DerivedCategory.Q.map (pieceIncl c hcL j) =
      DerivedCategory.Q.map φ ≫ inv (DerivedCategory.Q.map e) := hy₀
  obtain ⟨k, ψ, lk, hlk, hincl, -⟩ := exists_Q_map_eq_of_cone hK (hLκ j) (hcL j)
    (fun _ x => post_pieceIncl c hcL j x)
  have := ((isFibrantComplex_iff_isKInjective _).1 (hq k)).1
  obtain ⟨g, hg⟩ := CochainComplex.exists_Q_map_eq (y ≫ DerivedCategory.Q.map ψ)
  obtain ⟨z, hz, hgz⟩ := Cochain.exists_leftShift_eq_ofHom g
  refine ⟨k, z, fun p => hz (-p), ?_⟩
  have h₀ : DerivedCategory.Q.map (φ - g ≫ lk ≫ e) = 0 := by
    have hy' : DerivedCategory.Q.map φ = y ≫ DerivedCategory.Q.map (pieceIncl c hcL j) ≫ DerivedCategory.Q.map e := by
      refine (cancel_mono (inv (DerivedCategory.Q.map e))).1 ?_
      rw [Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      exact hy.symm
    rw [Functor.map_sub, sub_eq_zero, hy', Functor.map_comp, Functor.map_comp, hg, hincl,
      Category.assoc, Category.assoc]
  obtain ⟨h⟩ := CochainComplex.nonempty_homotopy_zero_of_Q_map_eq_zero h₀
  let t' : Cochain (reindexUp A S) (reindexUp A R) (-d) := t
  refine Cochain.exists_δ_eq_of_homotopy_leftShift
    (t := t' - z.comp ((c.vertexLeg k : Cochain _ _ 0).comp (Cochain.ofHom e) (add_zero 0))
        (add_zero (-d))) ?_ h
  rw [sub_eq_add_neg, sub_eq_add_neg, Cochain.leftShift_add, Cochain.leftShift_neg,
    Cochain.leftShift_comp_zero_cochain, Cochain.ofHom_add, Cochain.ofHom_neg, ← hgz, ← hlk,
    ← Cochain.ofHom_comp, ← Cochain.ofHom_comp, ← hφ]

/-- A class out of a presentable complex that vanishes in the fibrant replacement of a universal
apex vanishes along an edge of the diagram. -/
theorem exists_edge_boundary [IsGrothendieckAbelian.{w} A] {κ : Cardinal.{w}}
    [Fact κ.IsRegular]
    (hκ : ∀ ⦃X Y : CochainComplex A ℤ⦄ (i : X ⟶ Y),
      CochainComplex.generatingTrivialCofibrations.{w} A i →
        IsCardinalPresentable X κ ∧ IsCardinalPresentable Y κ)
    (hKs : ∀ n, Small.{w} (K.obj n)) (hK : SSet.IsCardinalFiltered.{w} κ K)
    (hq : ∀ k : K _⦋0⦌, IsFibrantComplex A ((q.app (op ⦋0⦌) k).obj 0))
    {c : TopCocone q T} (hc : c.IsUniversal Set.univ) {R : ChainComplex A ℤ}
    (e : reindexUp A T ⟶ reindexUp A R) [QuasiIso e]
    {S : ChainComplex A ℤ} {d : ℤ} [IsCardinalPresentable ((reindexUp A S)⟦d⟧) κ]
    [IsCardinalPresentable (CochainComplex.mappingCone (𝟙 ((reindexUp A S)⟦d⟧))) κ]
    (k : K _⦋0⦌) (z : (hom (k := ℤ) S ((q.app (op ⦋0⦌) k).obj 0)).X d)
    (hz : ∀ p, ((hom (k := ℤ) S ((q.app (op ⦋0⦌) k).obj 0)).d d p).hom z = 0)
    (w : (hom (k := ℤ) S R).X (d + 1))
    (hw : ((hom (k := ℤ) S R).d (d + 1) d).hom w =
      comp (k := ℤ) 0 d d (zero_add d) (comp (k := ℤ) 0 0 0 (add_zero 0)
        (Cochain.ofHom e : Cochain _ _ 0) (c.vertexLeg k)) z) :
    ∃ (j : K _⦋0⦌) (l : SSet.Edge k j) (h₀ : _) (h₁ : _)
      (w : (hom (k := ℤ) S ((q.app (op ⦋0⦌) j).obj 0)).X (d + 1)),
      ((hom (k := ℤ) S ((q.app (op ⦋0⦌) j).obj 0)).d (d + 1) d).hom w =
        comp (k := ℤ) ((0 : ℕ) : ℤ) d d (zero_add d)
          ((q.app (op ⦋1⦌) l.edge).valueAt 0 (i := 0) (j := 1)
            (U := (q.app (op ⦋0⦌) k).obj 0) (V := (q.app (op ⦋0⦌) j).obj 0) h₀ h₁ Fin.elim0)
          z := by
  obtain ⟨J, _, L, hL, TL, cL, hcL, hLκ, hcover, hJ, ⟨hcol⟩⟩ := exists_pieceColimit hKs hc (κ := κ)
  obtain ⟨j₀, hj₀⟩ := hcover 0 k
  have : IsIso (DerivedCategory.Q.map e) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso A e).2 inferInstance
  obtain ⟨φ, hφ⟩ := Cochain.exists_ofHom_eq_leftShift
    (z : Cochain (reindexUp A S) (reindexUp A ((q.app (op ⦋0⦌) k).obj 0)) (-d)) (by
      have := hz (d - 1)
      rw [show -d + 1 = -(d - 1) by omega]
      exact this)
  let x₀ : (L j₀ : SSet.{max u v}) _⦋0⦌ := ⟨k, hj₀⟩
  let l₀ : reindexUp A ((q.app (op ⦋0⦌) k).obj 0) ⟶ reindexUp A (TL j₀) :=
    Cocycle.homOf (Cocycle.mk _ 1 rfl ((cL j₀).δ_vertexLeg x₀))
  have hl₀ : (Cochain.ofHom l₀ : Cochain _ _ 0) = (cL j₀).vertexLeg x₀ :=
    Cocycle.cochain_ofHom_homOf_eq_coe _
  have h₀ : (DerivedCategory.Q.map φ ≫ DerivedCategory.Q.map l₀) ≫ DerivedCategory.Q.map (pieceIncl c hcL j₀) = 0 := by
    refine (cancel_mono (DerivedCategory.Q.map e)).1 ?_
    rw [zero_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    refine Cochain.Q_map_eq_zero_of_δ_eq ?_ hw
    have hincl : (Cochain.ofHom (l₀ ≫ pieceIncl c hcL j₀) : Cochain _ _ 0) = c.vertexLeg k := by
      rw [Cochain.ofHom_comp, hl₀]
      exact post_pieceIncl c hcL j₀ x₀
    rw [Category.assoc φ l₀, Category.assoc, Cochain.ofHom_comp, Cochain.ofHom_comp, hincl, hφ]
    exact (Cochain.leftShift_comp_zero_cochain _ _ _ _ _).symm
  obtain ⟨j₁, f, hf₀⟩ := (CochainComplex.homCommutes_Q_of_isColimit hκ hcol
    ((reindexUp A S)⟦d⟧)).2 j₀ _ h₀
  have hf : (DerivedCategory.Q.map φ ≫ DerivedCategory.Q.map l₀) ≫
      DerivedCategory.Q.map (pieceMap hL hcL (leOfHom f)) = 0 := hf₀
  obtain ⟨k₁, ψ, lk, -, -, hedge⟩ := exists_Q_map_eq_of_cone hK (hLκ j₁) (hcL j₁)
    (fun _ x => post_pieceIncl c hcL j₁ x)
  obtain ⟨l, hl₀', hl₁', hl⟩ := hedge ⟨k, hL (leOfHom f) _ hj₀⟩
  refine ⟨k₁, l, hl₀', hl₁', ?_⟩
  have := ((isFibrantComplex_iff_isKInjective _).1 (hq k₁)).1
  have h₁ : DerivedCategory.Q.map (φ ≫ l₀ ≫ pieceMap hL hcL (leOfHom f) ≫ ψ) = 0 := by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc,
      hf, zero_comp]
  obtain ⟨h⟩ := CochainComplex.nonempty_homotopy_zero_of_Q_map_eq_zero h₁
  refine Cochain.exists_δ_eq_of_homotopy_leftShift ?_ h
  have hv : (Cochain.ofHom (l₀ ≫ pieceMap hL hcL (leOfHom f) ≫ ψ) : Cochain _ _ 0) =
      (q.app (op ⦋1⦌) l.edge).valueAt 0 (i := 0) (j := 1) hl₀' hl₁' Fin.elim0 := by
    rw [← Category.assoc, Cochain.ofHom_comp]
    refine Eq.trans ?_ hl
    rw [Cochain.ofHom_comp, hl₀]
    exact congrArg (post ψ) (post_pieceMap hL hcL (leOfHom f) x₀)
  rw [Cochain.ofHom_comp, hv, hφ]
  exact (Cochain.leftShift_comp_zero_cochain _ _ _ _ _).symm

variable (A) in
omit [HasDerivedCategory A] in
/-- **Homology out of given complexes commutes with colimits over `κ`-filtered shapes**, for one
arbitrarily large regular cardinal `κ`. -/
theorem exists_cardinal_homologyCommutes [IsGrothendieckAbelian.{w} A] {ι : Type w}
    (s : ι → ChainComplex A ℤ) (lo : Cardinal.{w}) :
    ∃ κ : Cardinal.{w}, κ.IsRegular ∧ lo ≤ κ ∧ Cardinal.aleph0 ≤ κ ∧
      ∀ (i : ι) (K : SSet.{max u v}) (_ : ∀ n, Small.{w} (K.obj n))
        (_ : SSet.IsCardinalFiltered.{w} κ K) (q : K ⟶ dgNerve ℤ (ChainComplex A ℤ))
        (_ : ∀ k : K _⦋0⦌, IsFibrantComplex A ((q.app (op ⦋0⦌) k).obj 0))
        (T : ChainComplex A ℤ) (c : TopCocone q T) (_ : c.IsUniversal Set.univ)
        (R : ChainComplex A ℤ) (_ : IsFibrantComplex A R)
        (e : reindexUp A T ⟶ reindexUp A R) (_ : QuasiIso e),
        (∀ (d : ℤ) (t : (hom (k := ℤ) (s i) R).X d),
          (∀ p, ((hom (k := ℤ) (s i) R).d d p).hom t = 0) →
          ∃ (k : K _⦋0⦌) (z : (hom (k := ℤ) (s i) ((q.app (op ⦋0⦌) k).obj 0)).X d),
            (∀ p, ((hom (k := ℤ) (s i) ((q.app (op ⦋0⦌) k).obj 0)).d d p).hom z = 0) ∧
            ∃ w : (hom (k := ℤ) (s i) R).X (d + 1), ((hom (k := ℤ) (s i) R).d (d + 1) d).hom w =
              t - comp (k := ℤ) 0 d d (zero_add d) (comp (k := ℤ) 0 0 0 (add_zero 0)
                (Cochain.ofHom e : Cochain _ _ 0) (c.vertexLeg k)) z) ∧
        (∀ (d : ℤ) (k : K _⦋0⦌) (z : (hom (k := ℤ) (s i) ((q.app (op ⦋0⦌) k).obj 0)).X d),
          (∀ p, ((hom (k := ℤ) (s i) ((q.app (op ⦋0⦌) k).obj 0)).d d p).hom z = 0) →
          (∃ w : (hom (k := ℤ) (s i) R).X (d + 1), ((hom (k := ℤ) (s i) R).d (d + 1) d).hom w =
            comp (k := ℤ) 0 d d (zero_add d) (comp (k := ℤ) 0 0 0 (add_zero 0)
              (Cochain.ofHom e : Cochain _ _ 0) (c.vertexLeg k)) z) →
          ∃ (j : K _⦋0⦌) (l : SSet.Edge k j) (h₀ : _) (h₁ : _)
            (w : (hom (k := ℤ) (s i) ((q.app (op ⦋0⦌) j).obj 0)).X (d + 1)),
            ((hom (k := ℤ) (s i) ((q.app (op ⦋0⦌) j).obj 0)).d (d + 1) d).hom w =
              comp (k := ℤ) ((0 : ℕ) : ℤ) d d (zero_add d)
                ((q.app (op ⦋1⦌) l.edge).valueAt 0 (i := 0) (j := 1)
                  (U := (q.app (op ⦋0⦌) k).obj 0) (V := (q.app (op ⦋0⦌) j).obj 0) h₀ h₁
                  Fin.elim0) z) := by
  let _ : HasDerivedCategory A := HasDerivedCategory.standard _
  obtain ⟨κ, hκ, hlo, hgen, hpres⟩ :=
    CochainComplex.exists_cardinal_presentable_shifts A (fun i => reindexUp A (s i)) lo
  refine ⟨κ, hκ.out, hlo, hκ.out.aleph0_le, fun i K hKs hK q hq T c hc R hR e _ => ⟨?_, ?_⟩⟩
  · intro d t ht
    have := (hpres i d).1; have := (hpres i d).2
    exact exists_cycle_homologous hgen hKs hK hq hc hR e t ht
  · rintro d k z hz ⟨w, hw⟩
    have := (hpres i d).1; have := (hpres i d).2
    exact exists_edge_boundary hgen hKs hK hq hc e k z hz w hw

end InfinityCat
