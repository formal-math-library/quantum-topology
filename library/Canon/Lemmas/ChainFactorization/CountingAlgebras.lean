import Canon.InfinityCat.ClassifyingDiagram
import Canon.Lemmas.ChainFactorization.CountingCentre
import Canon.Lemmas.ChainFactorization.CubeAlgebras
import Canon.Lemmas.ChainFactorization.CubeProductFunctor
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal

/-!
# Algebras over the little cubes in the natural numbers under addition

A finite set of points has its number of points as value: this is an algebra over the little
`0`-cubes with the value `1` at a point.  In every dimension there is the algebra with all values
zero.

## Main definitions

* `ChainFactorization.pointAlgebra`, `ChainFactorization.zeroAlgebra`: these algebras.
* `ChainFactorization.zeroHochschild`: the constant map at the algebras of zeros between the
  ∞-groupoids of algebras.
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat FactorizationHomology

noncomputable section

namespace ChainFactorization

/-! ### Maps with given sums -/

variable {A : SSet.{0}} {L : Type} [AddCommMonoid L] [PartialOrder L]

/-- The sums of the source of an edge are at most the values of its target. -/
def IsSuperadditiveOnEdges (π : A ⟶ NFin.{0}) (mem : A _⦋0⦌ → ℕ → L) : Prop :=
  ∀ (e : A _⦋1⦌) (b : Fin ((π.app _ e : ComposableArrows FinPtd.{0} 1).obj 1).card),
    SumFam.push ((π.app _ e : ComposableArrows FinPtd.{0} 1).map' 0 1)
      (fun a : Fin ((π.app _ e : ComposableArrows FinPtd.{0} 1).obj 0).card => mem (A.δ 1 e) a) b ≤
        mem (A.δ 0 e) b

variable [IsOrderedAddMonoid L]

/-- The map to families with values that are superadditive on edges. -/
def sumLift (π : A ⟶ NFin.{0}) (mem : A _⦋0⦌ → ℕ → L) (h : IsSuperadditiveOnEdges π mem) :
    A ⟶ nerve (SumFam L) where
  app Δ := ↾fun p =>
    ({ obj := fun i => ⟨((π.app Δ p : ComposableArrows FinPtd.{0} Δ.unop.len).obj i).card,
        fun a => mem (A.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op p) a⟩
       map := fun {i j} f => ⟨(π.app Δ p : ComposableArrows FinPtd.{0} Δ.unop.len).map f,
           fun b => by
        let θ : ⦋1⦌ ⟶ Δ.unop := SimplexCategory.mkOfLe i j (leOfHom f)
        have he : ∀ (α : ComposableArrows FinPtd.{0} 1), α = π.app _ (A.map θ.op p) →
            ∀ (c : Fin (α.obj 1).card), SumFam.push (α.map' 0 1)
              (fun a : Fin (α.obj 0).card => mem (A.δ 1 (A.map θ.op p)) a) c ≤
                mem (A.δ 0 (A.map θ.op p)) c := by
          rintro α rfl c
          exact h _ c
        have h1 : A.δ 1 (A.map θ.op p) = A.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op p := by
          change A.map _ (A.map θ.op p) = _
          rw [← Functor.map_comp_apply, ← op_comp]
          exact congrArg (fun φ : ⦋0⦌ ⟶ Δ.unop => A.map φ.op p) (by ext x; fin_cases x; rfl)
        have h0 : A.δ 0 (A.map θ.op p) = A.map (SimplexCategory.const ⦋0⦌ Δ.unop j).op p := by
          change A.map _ (A.map θ.op p) = _
          rw [← Functor.map_comp_apply, ← op_comp]
          exact congrArg (fun φ : ⦋0⦌ ⟶ Δ.unop => A.map φ.op p) (by ext x; fin_cases x; rfl)
        have := he ((π.app Δ p : ComposableArrows FinPtd.{0} Δ.unop.len).whiskerLeft
          (SimplexCategory.toCat.map θ).toFunctor) (NatTrans.naturality_apply π θ.op p).symm b
        rw [h1, h0] at this
        exact this⟩
       map_id := fun i => Subtype.ext
        ((π.app Δ p : ComposableArrows FinPtd.{0} Δ.unop.len).map_id i)
       map_comp := fun f g => Subtype.ext
        ((π.app Δ p : ComposableArrows FinPtd.{0} Δ.unop.len).map_comp f g) } :
      ComposableArrows (SumFam L) Δ.unop.len)
  naturality Δ Δ' g := by
    ext p
    have key : ∀ (x y : ComposableArrows (SumFam L) Δ'.unop.len), (∀ i, x.obj i = y.obj i) →
        x ⋙ SumFam.index L = y ⋙ SumFam.index L → x = y := fun x y ho hxy =>
      CategoryTheory.Functor.ext ho fun i j f => (SumFam.index L).map_injective (by
        rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
        exact Functor.congr_hom hxy f)
    refine key _ _ (fun i => ?_) (NatTrans.naturality_apply π g p :)
    · have e1 := congrArg (fun α : ComposableArrows FinPtd.{0} Δ'.unop.len => α.obj i)
        (NatTrans.naturality_apply π g p)
      change (⟨_, fun a => mem _ a⟩ : SumFam L) = ⟨_, fun a => mem _ a⟩
      have gen : ∀ (m m' : FinPtd.{0}) (v v' : ℕ → L), m = m' → v = v' →
          (⟨m.card, fun a => v a⟩ : SumFam L) = ⟨m'.card, fun a => v' a⟩ := by
        rintro m _ v _ rfl rfl
        rfl
      refine gen _ _ _ _ e1 (congrArg mem
        ((Functor.map_comp_apply A g (SimplexCategory.const ⦋0⦌ Δ'.unop i).op p).symm.trans ?_))
      exact congrArg (fun φ : ⦋0⦌ ⟶ Δ.unop => A.map φ.op p) (by ext x; fin_cases x; rfl)

/-- Its value at a vertex. -/
theorem sumValue_sumLift (π : A ⟶ NFin.{0}) (mem : A _⦋0⦌ → ℕ → L) (h) (a : A _⦋0⦌) (n : ℕ)
    (hn : n < ((π.app _ a : ComposableArrows FinPtd.{0} 0).obj 0).card) :
    sumValue ((sumLift π mem h).app _ a) n = mem a n := by
  refine (dif_pos hn).trans ?_
  change mem (A.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a) n = _
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

/-- An edge of the map is coCartesian exactly where the sums exhaust the target. -/
theorem isCoCartesianEdge_sumLift (π : A ⟶ NFin.{0}) (mem : A _⦋0⦌ → ℕ → L) (h) (e : A _⦋1⦌)
    (hle : ∀ b : Fin ((π.app _ e : ComposableArrows FinPtd.{0} 1).obj 1).card,
      mem (A.δ 0 e) b ≤ SumFam.push ((π.app _ e : ComposableArrows FinPtd.{0} 1).map' 0 1)
        (fun a : Fin ((π.app _ e : ComposableArrows FinPtd.{0} 1).obj 0).card =>
          mem (A.δ 1 e) a) b) :
    IsCoCartesianEdge (SumFam.proj L) ((sumLift π mem h).app _ e) := by
  let x : ComposableArrows (SumFam L) 1 := (sumLift π mem h).app _ e
  refine (congrArg (IsCoCartesianEdge (SumFam.proj L)) (?_ : (sumLift π mem h).app (op ⦋1⦌) e =
    ComposableArrows.mk₁ (x.map' 0 1))).mpr ((SumFam.isCoCartesianEdge_iff _).2 fun b => ?_)
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h1 : A.δ 1 e = A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e :=
    congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => A.map φ.op e) (by ext x; fin_cases x; rfl)
  have h0 : A.δ 0 e = A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e :=
    congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => A.map φ.op e) (by ext x; fin_cases x; rfl)
  have := hle b
  rw [h1, h0] at this
  exact this

/-! ### The algebras -/

/-- A morphism of unions of points puts at most as many points into a member as it has. -/
theorem sum_cubeCount_le {X Y : FrFam.{0} 0} (f : X ⟶ Y)
    (hX : ∀ i, ∃ k : ℕ, X.piece i = Sum.inl k) (hY : ∀ i, ∃ k : ℕ, Y.piece i = Sum.inl k)
    (j : Fin Y.card) :
    SumFam.push (FrFam.Hom.index f) (fun i => cubeCount (X.piece i)) j ≤ cubeCount (Y.piece j) := by
  classical
  have hp : ∀ {P : Piece 0}, (∃ k : ℕ, P = Sum.inl k) →
      ∃ e : P.pts ≃ Fin (cubeCount P), True := by
    rintro P ⟨k, rfl⟩
    have : Unique (Cube 0) := ⟨⟨⟨0, fun i => i.elim0⟩⟩,
        fun x => Subtype.ext (funext fun i => i.elim0)⟩
    exact ⟨Equiv.prodUnique (Fin k) (Cube 0), trivial⟩
  have he : ∀ i : {i // FrFam.Hom.index f i = some j},
      ∃ e : Emb1 (X.piece i.1) (Y.piece j), f.1 i.1 = Sum.inr ⟨j, e⟩ := fun i => by
    have hi : (f.1 i.1).index = some j := i.2
    exact ⟨slotEmb _ hi, eq_slotEmb _ hi⟩
  let φ : (Σ i : {i // FrFam.Hom.index f i = some j}, Fin (cubeCount (X.piece i.1))) →
      Fin (cubeCount (Y.piece j)) := fun x =>
    (hp (hY j)).choose ((he x.1).choose.map ((hp (hX x.1.1)).choose.symm x.2))
  have hφ : Function.Injective φ := by
    rintro ⟨i, c⟩ ⟨i', c'⟩ h
    have h' := (hp (hY j)).choose.injective h
    by_cases hii : i = i'
    · subst hii
      have : c = c' := (hp (hX i.1)).choose.symm.injective ((he i).choose.2.1.injective h')
      rw [this]
    · exact absurd h' fun h' => Set.disjoint_left.1 (f.2 _ _ _ _ _ (fun e => hii (Subtype.ext e))
        (he i).choose_spec (he i').choose_spec) ⟨_, rfl⟩ ⟨_, h'.symm⟩
  have hc := Fintype.card_le_of_injective φ hφ
  rw [Fintype.card_sigma, Fintype.card_fin] at hc
  simp only [Fintype.card_fin] at hc
  refine le_of_eq_of_le ?_ hc
  rw [SumFam.push, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun i => by simp) _

/-- The number of points of the members of a family of unions of points. -/
def pointCount (v : (cubeFamilies.{0} 0 : SSet.{0}) _⦋0⦌) (i : ℕ) : ℕ :=
  if h : i < (FrOp.family v.1).card then cubeCount ((FrOp.family v.1).piece ⟨i, h⟩) else 0

/-- The data of an edge of unions of points. -/
theorem exists_edge_cubeFamilies (e : (cubeFamilies.{0} 0 : SSet.{0}) _⦋1⦌) :
    ∃ (X Y : FrFam.{0} 0) (f : X ⟶ Y) (hX : ∀ i, ∃ k : ℕ, X.piece i = Sum.inl k)
      (hY : ∀ i, ∃ k : ℕ, Y.piece i = Sum.inl k) (hr : FrFam.Hom.IsRectilinear f),
      e = ⟨_, edge_mem_cubeFamilies f hX hY hr⟩ ∧
      (cubeFamilies.proj.{0} 0).app _ e = ComposableArrows.mk₁ ((FrFam.indexFunctor 0).map f) ∧
      (∀ i : Fin X.card, pointCount ((cubeFamilies.{0} 0 : SSet.{0}).δ 1 e) i =
        cubeCount (X.piece i)) ∧
      ∀ i : Fin Y.card, pointCount ((cubeFamilies.{0} 0 : SSet.{0}).δ 0 e) i =
        cubeCount (Y.piece i) := by
  obtain ⟨e, hm⟩ := e
  obtain ⟨X, Y, f, rfl⟩ := FrOp.exists_eq_ofNerve_app_mk₁ e
  obtain ⟨hX, hY, hr⟩ := pieces_of_edge_mem_cubeFamilies f hm
  refine ⟨X, Y, f, hX, hY, hr, rfl, FrOp.proj_app_edge f, fun i => ?_, fun i => ?_⟩
  · have gen : ∀ v : (cubeFamilies.{0} 0 : SSet.{0}) _⦋0⦌, v.1 = FrOp.vertex X →
        pointCount v i = cubeCount (X.piece i) := by
      rintro ⟨_, hv⟩ rfl
      exact dif_pos i.2
    exact gen _ (FrOp.δ_one_ofNerve_app_mk₁ f)
  · have gen : ∀ v : (cubeFamilies.{0} 0 : SSet.{0}) _⦋0⦌, v.1 = FrOp.vertex Y →
        pointCount v i = cubeCount (Y.piece i) := by
      rintro ⟨_, hv⟩ rfl
      exact dif_pos i.2
    exact gen _ (FrOp.δ_zero_ofNerve_app_mk₁ f)

/-- The number of points does not decrease along edges. -/
theorem isSuperadditiveOnEdges_pointCount :
    IsSuperadditiveOnEdges (cubeFamilies.proj.{0} 0) pointCount := by
  intro e
  obtain ⟨X, Y, f, hX, hY, -, -, hp, h1, h0⟩ := exists_edge_cubeFamilies e
  rw [hp]
  intro b
  refine le_of_le_of_eq (le_of_eq_of_le ?_ (sum_cubeCount_le f hX hY b)) (h0 b).symm
  exact congrArg (fun x => SumFam.push (FrFam.Hom.index f) x b) (funext h1)

/-- The map that counts points. -/
def pointMap : (cubeFamilies.{0} 0 : SSet.{0}) ⟶ nerve (SumFam ℕ) :=
  sumLift _ pointCount isSuperadditiveOnEdges_pointCount

/-- Counting points is symmetric monoidal. -/
theorem isSymMonFunctor_pointMap :
    IsSymMonFunctor (cubeFamilies.proj.{0} 0) (SumFam.proj ℕ) pointMap := by
  refine ⟨rfl, fun e he => isCoCartesianEdge_sumLift _ _ _ e ?_⟩
  obtain ⟨X, Y, f, hX, hY, hr, rfl, hp, h1, h0⟩ := exists_edge_cubeFamilies e
  rw [hp]
  intro b
  obtain ⟨⟨m⟩, P⟩ := X
  obtain ⟨k, rfl⟩ : ∃ k : Fin m → ℕ, P = fun i => Sum.inl (k i) :=
    ⟨fun i => (hX i).choose, funext fun i => (hX i).choose_spec⟩
  obtain ⟨N, f', hf', hN, hα, -⟩ :=
    exists_isCoCartesianEdge_cubeFamilies.{0} (n := 0) k (FrFam.Hom.index f)
  obtain ⟨σ, h2, hd, hσ⟩ := he.exists_two_simplex ⟨_, hf'⟩
    (Subtype.ext ((FrOp.δ_one_ofNerve_app_mk₁ f').trans (FrOp.δ_one_ofNerve_app_mk₁ f).symm))
    (ComposableArrows.mk₂ ((FrFam.indexFunctor 0).map f) (𝟙 ((FrFam.indexFunctor 0).obj Y)))
    ((nerve.δ₂_mk₂_eq _ _).trans (FrOp.proj_app_edge f).symm)
    ((nerve.δ₁_mk₂_eq _ _).trans ((congrArg ComposableArrows.mk₁
      ((Category.comp_id _).trans hα.symm)).trans (FrOp.proj_app_edge f').symm))
  let e' : (cubeFamilies.{0} 0 : SSet.{0}) _⦋1⦌ := (cubeFamilies.{0} 0 : SSet.{0}).δ 0 σ
  obtain ⟨X', Y', h, hX', hY', -, he', hp', h1', h0'⟩ := exists_edge_cubeFamilies e'
  have hd1 : (cubeFamilies.{0} 0 : SSet.{0}).δ 1 e' =
      (cubeFamilies.{0} 0 : SSet.{0}).δ 0 ⟨_,
          edge_mem_cubeFamilies f (fun i => ⟨k i, rfl⟩) hY hr⟩ :=
    (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm.trans
      (congrArg _ h2)
  have hd0 : (cubeFamilies.{0} 0 : SSet.{0}).δ 0 e' =
      (cubeFamilies.{0} 0 : SSet.{0}).δ 0 ⟨_, hf'⟩ :=
    (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).symm.trans (congrArg _ hd)
  have h0e : (cubeFamilies.proj.{0} 0).app _ e' =
      ComposableArrows.mk₁ (𝟙 ((FrFam.indexFunctor 0).obj Y)) := by
    change (cubeFamilies.proj.{0} 0).app _ ((cubeFamilies.{0} 0 : SSet.{0}).δ 0 σ) = _
    rw [SSet.δ_naturality_apply, hσ]
    exact nerve.δ₀_mk₂_eq _ _
  have hle := isSuperadditiveOnEdges_pointCount e'
  rw [h0e] at hle
  have hb := hle b
  rw [hd1, hd0] at hb
  refine le_trans (le_of_eq_of_le ?_ hb) (le_of_eq ?_)
  · refine ((congrFun (SumFam.push_some _) b).trans ?_).symm
    rfl
  · rw [show pointCount ((cubeFamilies.{0} 0 : SSet.{0}).δ 0 ⟨_, hf'⟩) b = N b from by
      have gen : ∀ v : (cubeFamilies.{0} 0 : SSet.{0}) _⦋0⦌,
          v.1 = FrOp.vertex (FrFam.of fun j => Sum.inl (N j)) → pointCount v b = N b := by
        rintro ⟨_, hv⟩ rfl
        exact dif_pos b.2
      exact gen _ (FrOp.δ_zero_ofNerve_app_mk₁ f')]
    refine (hN b).trans (Eq.trans (b := SumFam.push (FrFam.Hom.index f)
      (fun i => cubeCount (Sum.inl (k i) : Piece 0)) b) ?_ ?_)
    · exact Finset.sum_filter _ _
    · exact (congrArg (fun x => SumFam.push (FrFam.Hom.index f) x b) (funext h1)).symm

/-- The algebra over the little `0`-cubes with the value `1` at a point. -/
def pointAlgebra : (FunTensor (cubeFamilies.proj.{0} 0) (SumFam.proj ℕ) : SSet.{0}) _⦋0⦌ :=
  ⟨homVertexEquiv _ _ pointMap,
    (vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv _ _) isSymMonFunctor_pointMap.1),
    (vertex_mem_fullSubcomplex_iff _).2 (by
      change IsSymMonFunctor _ _ ((homVertexEquiv _ _).symm (homVertexEquiv _ _ _))
      rw [Equiv.symm_apply_apply]
      exact isSymMonFunctor_pointMap)⟩

/-- The zero map. -/
def zeroMap (p : A ⟶ NFin.{0}) : A ⟶ nerve (SumFam ℕ) :=
  sumLift p (fun _ _ => 0) fun _ b => le_of_eq (Finset.sum_eq_zero fun _ _ => by split <;> rfl)

/-- The algebra over the little intervals with all values zero. -/
def zeroAlgebra (d : ℕ) : (FunTensor (cubeFamilies.proj.{0} d) (SumFam.proj ℕ) : SSet.{0}) _⦋0⦌ :=
  ⟨homVertexEquiv _ _ (zeroMap (cubeFamilies.proj.{0} d)),
    (vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv _ _)
      (rfl : zeroMap (cubeFamilies.proj.{0} d) ≫ SumFam.proj ℕ = _)),
    (vertex_mem_fullSubcomplex_iff _).2 (by
      change IsSymMonFunctor _ _ ((homVertexEquiv _ _).symm (homVertexEquiv _ _ _))
      rw [Equiv.symm_apply_apply]
      exact ⟨rfl, fun e _ => isCoCartesianEdge_sumLift _ _ _ e fun _ => Nat.zero_le _⟩)⟩

/-- At one point the algebra has the value one, and the zero algebra zero at one cube. -/
theorem sumValue_pointAlgebra_zeroAlgebra (d : ℕ) :
    sumValue ((countFunctor pointAlgebra).app _ (cubesVertex fun _ : Fin 1 => 1)) 0 = 1 ∧
      sumValue ((countFunctor (zeroAlgebra d)).app _ (cubesVertex fun _ : Fin 1 => 1)) 0 = 0 := by
  have hc : ∀ (n : ℕ), 0 < (((cubeFamilies.proj.{0} n).app _
      (cubesVertex fun _ : Fin 1 => 1) : ComposableArrows FinPtd.{0} 0).obj 0).card := fun n =>
    lt_of_lt_of_eq Nat.one_pos (congrArg (fun y : ComposableArrows FinPtd.{0} 0 => (y.obj 0).card)
      (FrOp.proj_app_vertex (cubesVertex.{0} (d := n) fun _ : Fin 1 => 1).1)).symm
  constructor
  · unfold countFunctor pointAlgebra
    rw [Equiv.symm_apply_apply]
    exact (sumValue_sumLift _ _ _ _ 0 (hc 0)).trans (dif_pos Nat.one_pos)
  · unfold countFunctor zeroAlgebra
    rw [Equiv.symm_apply_apply]
    exact sumValue_sumLift _ _ _ _ 0 (hc d)

/-! ### The constant map at the algebra of zeros -/

variable (d : ℕ)

/-- The ∞-groupoid of algebras over the little `d`-cubes in the natural numbers. -/
abbrev natAlgebras : SSet.{0} :=
  (core (FunTensor (cubeFamilies.proj.{0} d) (SumFam.proj ℕ) : SSet.{0}) : SSet.{0})

/-- Every algebra is a vertex of the ∞-groupoid of algebras. -/
theorem mem_core_natAlgebras
    (B : (FunTensor (cubeFamilies.proj.{0} d) (SumFam.proj ℕ) : SSet.{0}) _⦋0⦌) :
    B ∈ (core (FunTensor (cubeFamilies.proj.{0} d) (SumFam.proj ℕ) : SSet.{0})).obj (op ⦋0⦌) :=
  fun e => isInvertibleEdge_of_edge_eq (f := SSet.Edge.id B)
    (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ =>
      (FunTensor (cubeFamilies.proj.{0} d) (SumFam.proj ℕ) : SSet.{0}).map θ.op B)
      (Subsingleton.elim (SimplexCategory.σ 0) e)) (isInvertibleEdge_id _)

/-- The map that takes every algebra to the algebra of zeros over the cubes of one dimension
more. -/
def zeroHochschild : natAlgebras d ⟶ natAlgebras (d + 1) :=
  SSet.const ⟨zeroAlgebra (d + 1), mem_core_natAlgebras (d + 1) _⟩

end ChainFactorization
