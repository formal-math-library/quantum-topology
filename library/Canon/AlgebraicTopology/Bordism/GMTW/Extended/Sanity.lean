import Canon.AlgebraicTopology.Bordism.GMTW.Extended
import Canon.AlgebraicTopology.Bordism.GMTW.MadsenTillmann.Sanity
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# Tests of the realisation and of the `Γ`-space of the deloopings

The realisation is diagonal, remembers the morphisms and the simplices of the spaces, one copy gives the Thom spaces back, the
copies meet only at infinity, pointed maps act on their indices, and the stages inject into the
colimit. The value at `⟨0⟩` is a point, that at `⟨1⟩` is the infinite loop space, the Segal maps
are projections and the transitions are the structure maps of the spectrum.
-/

noncomputable section

namespace GMTW.ExtendedSanity

open CategoryTheory Limits Opposite Simplicial Topology HigherCat MadsenTillmannSanity
open scoped Topology.Homotopy unitInterval

/-! ### The realisation -/

/-- The `p`-simplices are those of the value at the diagonal multi-index. -/
theorem realization_obj {n : ℕ} (X : NUpleSimplicialSpace.{0} n) (p : SimplexCategoryᵒᵖ) :
    ((NUpleSimplicialSpace.realization n).obj X).obj p =
      (X.obj (op fun _ => p.unop)).obj p :=
  rfl

/-- An operator acts in every direction at once. -/
theorem realization_map {n : ℕ} (X : NUpleSimplicialSpace.{0} n) {p q : SimplexCategory}
    (f : q ⟶ p) (x : ((NUpleSimplicialSpace.realization n).obj X).obj (op p)) :
    ((NUpleSimplicialSpace.realization n).obj X).map f.op x =
      (X.obj (op fun _ => q)).map f.op ((X.map (Quiver.Hom.op (fun _ => f :
        (fun _ : Fin n => q) ⟶ fun _ => p))).app (op p) x) :=
  rfl

/-- The category with one arrow between two objects, with discrete spaces. -/
def arrow : NUpleSimplicialSpace.{0} 1 :=
  (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ (Δ[1] : SSet.{0}) ⋙
    Functor.const SimplexCategoryᵒᵖ

/-- Its realisation is the interval: two degenerate edges and one other. -/
theorem card_edges_arrow :
    Nat.card (((NUpleSimplicialSpace.realization 1).obj arrow).obj (op ⦋1⦌)) = 3 := by
  show Nat.card ((Δ[1] : SSet.{0}).obj (op ⦋1⦌)) = 3
  rw [Nat.card_congr (SSet.stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋1⦌)),
    Nat.card_congr (SimplexCategory.homEquivOrderHom (a := ⦋1⦌) (b := ⦋1⦌))]
  let e : (Fin 2 →o Fin 2) ≃ {f : Fin 2 → Fin 2 // ∀ i j, i ≤ j → f i ≤ f j} :=
    ⟨fun f => ⟨f.toFun, f.monotone'⟩, fun f => ⟨f.1, f.2⟩, fun _ => rfl, fun _ => rfl⟩
  show Nat.card (Fin 2 →o Fin 2) = 3
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- The completion of a space is the space: a constant multisimplicial space is realised by its
value. -/
theorem realization_const (n : ℕ) (S : SSet.{0}) :
    Nonempty ((NUpleSimplicialSpace.realization n).obj ((Functor.const _).obj S) ≅ S) :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl⟩

theorem card_interval_edges : Nat.card ((Δ[1] : SSet.{0}).obj (op ⦋1⦌)) = 3 :=
  card_edges_arrow

/-- With the interval as space direction and no other, the realisation keeps the edges of the
space: three, where the vertices of the space are two. -/
theorem card_edges_const_interval (n : ℕ) :
    Nat.card (((NUpleSimplicialSpace.realization n).obj
      ((Functor.const _).obj (Δ[1] : SSet.{0}))).obj (op ⦋1⦌)) = 3 :=
  card_interval_edges

/-- The arrow times the interval: an arrow in the simplicial direction and a path in the space
direction. -/
def arrowTimesInterval : NUpleSimplicialSpace.{0} 1 :=
  (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ (Δ[1] : SSet.{0}) ⋙
    Functor.const SimplexCategoryᵒᵖ ⋙ MonoidalCategory.tensorRight (Δ[1] : SSet.{0})

/-- Its realisation is the square: nine edges, three in each of the two directions. -/
theorem card_edges_arrowTimesInterval :
    Nat.card (((NUpleSimplicialSpace.realization 1).obj arrowTimesInterval).obj (op ⦋1⦌)) = 9 := by
  show Nat.card ((Δ[1] : SSet.{0}).obj (op ⦋1⦌) × (Δ[1] : SSet.{0}).obj (op ⦋1⦌)) = 9
  rw [Nat.card_prod, card_interval_edges]

/-- The product of the arrow in each of two directions, with discrete spaces. -/
def arrowSquare : NUpleSimplicialSpace.{0} 2 :=
  ((Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).op ⋙ (Δ[1] : SSet.{0})).prod'
      ((Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op ⋙ (Δ[1] : SSet.{0})) ⋙
    MonoidalCategory.tensor (Type 0) ⋙ Functor.const SimplexCategoryᵒᵖ

/-- It is realised by the square: nine edges, three in each of the two directions. -/
theorem card_edges_arrowSquare :
    Nat.card (((NUpleSimplicialSpace.realization 2).obj arrowSquare).obj (op ⦋1⦌)) = 9 := by
  show Nat.card ((Δ[1] : SSet.{0}).obj (op ⦋1⦌) × (Δ[1] : SSet.{0}).obj (op ⦋1⦌)) = 9
  rw [Nat.card_prod, card_interval_edges]

/-! ### The copies -/

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The point of the `i`-th copy. -/
def inCopy {k n : ℕ} (i : Fin (k + 1)) (t : thomLevel θ n) : Copies θ k n := Quot.mk _ (i, t)

/-- The copy in which a point lies and where it lies there, unless it is the common infinity. -/
def summand {k n : ℕ} : Copies θ k n → Option (Fin (k + 1) × (Over θ n × (Fin n → ℝ))) :=
  Quot.lift (fun p => if p.1 = 0 then none else (interior θ p.2).map (Prod.mk p.1)) (by
    rintro ⟨i, t⟩ ⟨j, u⟩ ⟨h, h'⟩
    have key : ∀ (i : Fin (k + 1)) t, i = 0 ∨ t = infinity θ n →
        (if i = 0 then none else (interior θ t).map (Prod.mk i)) = none := by
      rintro i t (h | rfl)
      · exact if_pos h
      · split_ifs <;> rfl
    exact (key i t h).trans (key j u h').symm)

/-- The copies meet only at infinity. -/
theorem inCopy_eq_iff {k n : ℕ} {i j : Fin (k + 1)} {t u : thomLevel θ n} :
    inCopy θ i t = inCopy θ j u ↔
      ((i = 0 ∨ t = infinity θ n) ∧ (j = 0 ∨ u = infinity θ n)) ∨ (i = j ∧ t = u) := by
  refine ⟨fun h => ?_, fun h => h.elim (fun h => Quot.sound h) fun h => by rw [h.1, h.2]⟩
  have h' := congrArg (summand θ) h
  have none_iff : ∀ (i : Fin (k + 1)) t, summand θ (inCopy θ i t) = none ↔ (i = 0 ∨ t = infinity θ n) := by
    intro i t
    show (if i = 0 then none else (interior θ t).map (Prod.mk i)) = none ↔ _
    split_ifs with hi
    · simp [hi]
    · rw [Option.map_eq_none_iff]
      exact ⟨fun e => .inr (interior_injective θ (e.trans (interior_infinity θ).symm)),
        fun e => by rw [e.resolve_left hi]; rfl⟩
  by_cases hn : summand θ (inCopy θ i t) = none
  · exact .inl ⟨(none_iff i t).1 hn, (none_iff j u).1 (h' ▸ hn)⟩
  · have hi : i ≠ 0 := fun e => hn ((none_iff i t).2 (.inl e))
    have hj : j ≠ 0 := fun e => hn (h'.trans ((none_iff j u).2 (.inl e)))
    have e : (interior θ t).map (Prod.mk i) = (interior θ u).map (Prod.mk j) :=
      (if_neg hi).symm.trans (h'.trans (if_neg hj))
    obtain ⟨z, hz⟩ : ∃ z, interior θ t = some z := Option.ne_none_iff_exists'.1 fun e0 =>
      hn ((if_neg hi).trans (by rw [e0]; rfl))
    rw [hz] at e
    obtain ⟨w, hw, hw'⟩ := Option.map_eq_some_iff.1 e.symm
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hw'
    exact .inr ⟨rfl, interior_injective θ (hz.trans hw.symm)⟩

/-- One copy is the Thom space. -/
def oneCopy (n : ℕ) : thomLevel θ n ≃ₜ Copies θ 1 n where
  toFun := inCopy θ 1
  invFun := Quot.lift (fun p => if p.1 = 0 then infinity θ n else p.2) (by
    rintro ⟨i, t⟩ ⟨j, u⟩ ⟨h, h'⟩
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp)
  left_inv := fun t => if_neg (by simp)
  right_inv := by
    intro c
    induction c using Quot.ind with
    | mk p =>
      obtain ⟨i, t⟩ := p
      show inCopy θ 1 (if i = 0 then infinity θ n else t) = inCopy θ i t
      split_ifs with hi
      · exact (inCopy_eq_iff θ).2 (.inl ⟨.inr rfl, .inl hi⟩)
      · rw [show i = 1 by fin_cases i <;> simp_all]
  continuous_toFun := continuous_quot_mk.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_quot_lift _ (continuous_prod_of_discrete_left.2 fun i => by
    by_cases hi : i = 0 <;> simp only [hi, if_true, if_false]
    exacts [continuous_const, continuous_id])

/-- The Thom space is the space of one copy, by the inclusion of the copy. -/
theorem exists_homeomorph_copies_one (n : ℕ) :
    ∃ e : thomLevel θ n ≃ₜ Copies θ 1 n, ∀ t, e t = inCopy θ 1 t :=
  ⟨oneCopy θ n, fun _ => rfl⟩

/-! ### The loops and the colimit -/

/-- A constant loop of length `0`. -/
def stageZero {k : ℕ} (c : Copies θ k (d + 0)) : copiesLoops θ k 0 :=
  ⟨ContinuousMap.const _ c, fun _ ⟨i, _⟩ => i.elim0⟩

/-- The class of a stage in the `Γ`-space. -/
def gammaStage (k m : ℕ) (f : copiesLoops θ k m) :
    (infiniteLoopGamma θ).obj (show SegalGamma from k) :=
  colimit.ι (copiesStages θ k) m f

/-- A pointed map sends the `i`-th copy to the `φ i`-th one. -/
theorem map_gammaStage_inCopy {k l : ℕ} (φ : @Quiver.Hom SegalGamma _ k l) (i : Fin (k + 1))
    (t : thomLevel θ (d + 0)) :
    (infiniteLoopGamma θ).map φ (gammaStage θ k 0 (stageZero θ (inCopy θ i t))) =
      gammaStage θ l 0 (stageZero θ (inCopy θ (φ.hom.toFun i) t)) := by
  have h := ConcreteCategory.congr_hom (ι_colimMap (copiesStagesMap θ φ) 0)
    (stageZero θ (inCopy θ i t))
  exact h

theorem injective_copiesStructureMap_half (k n : ℕ) :
    Function.Injective fun c => copiesStructureMap θ k n (c, half) := by
  intro a b h
  induction a using Quot.ind with | mk a => ?_
  induction b using Quot.ind with | mk b => ?_
  have hinf : ∀ t, structureMap θ n (t, half) = infinity θ (n + 1) ↔ t = infinity θ n := fun t =>
    ⟨fun e => injective_structureMap_half θ n (e.trans (structureMap_infinity θ n half).symm),
      fun e => by rw [e]; rfl⟩
  rcases (inCopy_eq_iff θ).1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Quot.sound ⟨h1.imp_right (hinf _).1, h2.imp_right (hinf _).1⟩
  · exact congrArg (Quot.mk _) (Prod.ext h1 (injective_structureMap_half θ n h2))

theorem injective_copiesLoopsSucc (k m : ℕ) : Function.Injective (copiesLoopsSucc θ k m) :=
  fun f g h => GenLoop.ext _ _ fun p => injective_copiesStructureMap_half θ k (d + m) (by
    have h' := DFunLike.congr_fun (congrArg Subtype.val h)
      (Fin.snoc (α := fun _ => I) p half)
    simp only [copiesLoopsSucc, ContinuousMap.coe_mk, Fin.init_snoc, Fin.snoc_last] at h'
    exact h')

theorem injective_copiesStages_map (k : ℕ) : ∀ {j : ℕ} (φ : 0 ⟶ j),
    Function.Injective ((copiesStages θ k).map φ) := by
  intro j φ
  induction j with
  | zero =>
    intro a b h
    simpa [Subsingleton.elim φ (𝟙 0)] using h
  | succ j ih =>
    rw [Subsingleton.elim φ (homOfLE (Nat.zero_le j) ≫ homOfLE (Nat.le_succ j)), Functor.map_comp,
      Functor.ofSequence_map_homOfLE_succ]
    exact (injective_copiesLoopsSucc θ k j).comp (ih (homOfLE (Nat.zero_le j)))

/-- A loop and its suspension have the same class. -/
theorem stage_copiesLoopsSucc (k m : ℕ) (f : copiesLoops θ k m) :
    gammaStage θ k (m + 1) (copiesLoopsSucc θ k m f) = gammaStage θ k m f := by
  have h := ConcreteCategory.congr_hom
    (colimit.w (copiesStages θ k) (homOfLE (Nat.le_succ m))) f
  rw [Functor.ofSequence_map_homOfLE_succ] at h
  exact h

/-- The first stage injects into the `Γ`-space. -/
theorem injective_gammaStage (k : ℕ) : Function.Injective (gammaStage θ k 0) := by
  intro f g h
  have hc := isColimitOfPreserves (forget TopCat.{0}) (colimit.isColimit (copiesStages θ k))
  obtain ⟨j, φ, ψ, e⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hc).1 h
  rw [Subsingleton.elim ψ φ] at e
  exact injective_copiesStages_map θ k φ e

theorem injective_gammaStage_one (k : ℕ) : Function.Injective (gammaStage θ k 1) := by
  intro f g h
  have hc := isColimitOfPreserves (forget TopCat.{0}) (colimit.isColimit (copiesStages θ k))
  obtain ⟨j, φ, ψ, e⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hc).1 h
  rw [Subsingleton.elim ψ φ] at e
  have : ∀ j : ℕ, Function.Injective ((copiesStages θ k).map (homOfLE (Nat.le_add_right 1 j))) := by
    intro j
    induction j with
    | zero =>
      intro a b h
      simpa [Subsingleton.elim (homOfLE (Nat.le_add_right 1 0)) (𝟙 (1 : ℕ))] using h
    | succ j ih =>
      rw [Subsingleton.elim (homOfLE (Nat.le_add_right 1 (j + 1)))
        (homOfLE (Nat.le_add_right 1 j) ≫ homOfLE (Nat.le_succ (1 + j))), Functor.map_comp,
        Functor.ofSequence_map_homOfLE_succ]
      exact (injective_copiesLoopsSucc θ k (1 + j)).comp ih
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom φ)
  rw [Subsingleton.elim φ (homOfLE (Nat.le_add_right 1 i))] at e
  exact this i e

/-- The loops of the second stage inject into the `Γ`-space. -/
theorem exists_injective_loops (k : ℕ) :
    ∃ ι : copiesLoops θ k 1 → (infiniteLoopGamma θ).obj (show SegalGamma from k),
      Function.Injective ι :=
  ⟨gammaStage θ k 1, injective_gammaStage_one θ k⟩

/-- Over the time line the first stage at `⟨1⟩` has two points. -/
theorem exists_ne_stage_zero : ∃ f g : copiesLoops (axis 0) 1 0, f ≠ g := by
  obtain ⟨x, -⟩ := exists_over 1 one_pos
  refine ⟨stageZero (axis 0) (inCopy (axis 0) 1 (mk (axis 0) (zeroVector (axis 0) x))),
    GenLoop.const, fun h => ?_⟩
  have h' := DFunLike.congr_fun (congrArg Subtype.val h) Fin.elim0
  rcases (inCopy_eq_iff (axis 0)).1 h' with ⟨h1, -⟩ | ⟨h1, -⟩
  · rcases h1 with h1 | h1
    · exact absurd h1 (by decide)
    · have := (mk_eq_infinity_iff (axis 0) _).1 h1
      simp [zeroVector] at this
  · exact absurd h1 (by decide)

/-- A trivial bundle is the pullback of the universal one along a constant map. -/
theorem exists_bundle_iso : ∃ e : Unit → (EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] ((axis 0) ()).1),
    ∀ i : ℕ, Continuous fun p : Unit × EuclideanSpace ℝ (Fin 1) =>
      (e p.1 p.2 : ℕ →₀ ℝ) i := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] ((axis 0) ()).1 :=
    ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).trans (LinearEquiv.funUnique (Fin 1) ℝ ℝ)).trans
      (LinearEquiv.toSpanNonzeroSingleton ℝ (ℕ →₀ ℝ) (Finsupp.single 0 1)
        (Finsupp.single_ne_zero.2 one_ne_zero))
  exact ⟨fun _ => e, fun i => (LinearMap.continuous_of_finiteDimensional
    ((Finsupp.lapply i).comp (((axis 0) ()).1.subtype.comp e.toLinearMap))).comp continuous_snd⟩

/-! ### The values of the `Γ`-space -/

/-- The value at `⟨0⟩` is one point: copy `0` is collapsed, so the copies of `⟨0⟩` are the point at
infinity alone. -/
theorem infiniteLoopGamma_zero :
    Nonempty ((infiniteLoopGamma θ).obj (show SegalGamma from (0 : ℕ))) ∧
      Subsingleton ((infiniteLoopGamma θ).obj (show SegalGamma from (0 : ℕ))) ∧
      ∀ n, Subsingleton (Copies θ 0 n) := by
  have hc : ∀ n (c : Copies θ 0 n), c = copiesInfinity θ 0 n := fun n c => by
    induction c using Quot.ind with
    | mk p => exact Quot.sound ⟨.inl (Subsingleton.elim (α := Fin 1) _ _), .inl rfl⟩
  refine ⟨⟨gammaStage θ 0 0 GenLoop.const⟩, ⟨fun a b => ?_⟩,
    fun n => ⟨fun c c' => (hc n c).trans (hc n c').symm⟩⟩
  obtain ⟨i, f, rfl⟩ := Concrete.colimit_exists_rep (copiesStages θ 0) a
  obtain ⟨j, g, rfl⟩ := Concrete.colimit_exists_rep (copiesStages θ 0) b
  have h : ∀ (m : ℕ) (f : copiesLoops θ 0 m), gammaStage θ 0 m f = gammaStage θ 0 0 GenLoop.const := by
    intro m f
    induction m with
    | zero => rw [show f = GenLoop.const from GenLoop.ext _ _ fun p => hc _ _]
    | succ m ih =>
      rw [show f = copiesLoopsSucc θ 0 m GenLoop.const from
        GenLoop.ext _ _ fun p => (hc _ _).trans (hc _ _).symm]
      exact (stage_copiesLoopsSucc θ 0 m GenLoop.const).trans (ih _)
  exact (h i f).trans (h j g).symm

/-- The transitions of the colimit are the structure maps of the spectrum in each copy: a loop in
the `i`-th copy and its suspension by the structure map have the same class. -/
theorem infiniteLoopGamma_structureMap (k m : ℕ) (i : Fin (k + 1))
    (f : C(Fin m → I, thomLevel θ (d + m))) (a : copiesLoops θ k m) (b : copiesLoops θ k (m + 1))
    (ha : ∀ p, a.1 p = inCopy θ i (f p))
    (hb : ∀ p, b.1 p = inCopy θ i (structureMap θ (d + m) (f (Fin.init p), p (Fin.last m)))) :
    (infiniteLoopGamma θ).map (𝟙 (show SegalGamma from k)) (gammaStage θ k (m + 1) b) =
      gammaStage θ k m a := by
  rw [show b = copiesLoopsSucc θ k m a from GenLoop.ext _ _ fun p => by
    show b.1 p = copiesStructureMap θ k (d + m) (a.1 (Fin.init p), p (Fin.last m))
    rw [ha, hb]
    rfl, CategoryTheory.Functor.map_id]
  exact stage_copiesLoopsSucc θ k m a

/-- A pointed map sends the loops of the `i`-th copy to the `φ i`-th one. -/
theorem infiniteLoopGamma_map_loop {k l m : ℕ} (φ : @Quiver.Hom SegalGamma _ k l) (i : Fin (k + 1))
    (f : C(Fin m → I, thomLevel θ (d + m))) (a : copiesLoops θ k m) (b : copiesLoops θ l m)
    (ha : ∀ p, a.1 p = inCopy θ i (f p)) (hb : ∀ p, b.1 p = inCopy θ (φ.hom.toFun i) (f p)) :
    (infiniteLoopGamma θ).map φ (gammaStage θ k m a) = gammaStage θ l m b := by
  rw [show b = copiesLoopsMap θ φ.hom.toFun φ.hom.map_point m a from GenLoop.ext _ _ fun p => by
    show b.1 p = copiesMap θ φ.hom.toFun φ.hom.map_point (d + m) (a.1 p)
    rw [ha, hb]
    rfl]
  exact ConcreteCategory.congr_hom (ι_colimMap (copiesStagesMap θ φ) m) a

/-- The Segal maps are the projections: the `β`-th keeps the loops of the copy `β + 1` and sends
those of every other copy to the base point, copy `0` included. -/
theorem infiniteLoopGamma_segalMorphism (k m : ℕ) (β : Fin k) (i : Fin (k + 1))
    (f : C(Fin m → I, thomLevel θ (d + m))) (a : copiesLoops θ k m) (b : copiesLoops θ 1 m)
    (ha : ∀ p, a.1 p = inCopy θ i (f p)) (hb : ∀ p, b.1 p = inCopy θ 1 (f p)) :
    (infiniteLoopGamma θ).map (SegalGamma.segalMorphism k β) (gammaStage θ k m a) =
      if i = β.succ then gammaStage θ 1 m b else gammaStage θ 1 m GenLoop.const := by
  split_ifs with h
  · refine infiniteLoopGamma_map_loop θ _ i f a b ha fun p => (hb p).trans ?_
    subst h
    exact congrArg (inCopy θ · (f p)) (if_pos rfl).symm
  · refine infiniteLoopGamma_map_loop θ _ i f a _ ha fun p => (inCopy_eq_iff θ).2 (.inl ⟨.inl rfl, .inl ?_⟩)
    exact if_neg fun e => h (Fin.ext e)

/-- Over the time line, a constant map to a line, the value at `⟨1⟩` is no point. -/
theorem infiniteLoopGamma_one_nontrivial :
    ∃ θ : C(Unit, TopCat.infiniteGrassmannian 1),
      Nontrivial ((infiniteLoopGamma θ).obj (show SegalGamma from (1 : ℕ))) := by
  obtain ⟨f, g, h⟩ := exists_ne_stage_zero
  exact ⟨axis 0, ⟨gammaStage (axis 0) 1 0 f, gammaStage (axis 0) 1 0 g,
    fun e => h (injective_gammaStage (axis 0) 1 e)⟩⟩

/-- The Thom spaces of equal indices. -/
def levelCast {n n' : ℕ} (h : n = n') : thomLevel θ n ≃ₜ thomLevel θ n' :=
  h ▸ Homeomorph.refl _

theorem levelCast_infinity {n n' : ℕ} (h : n = n') :
    levelCast θ h (infinity θ n) = infinity θ n' := by
  subst h
  rfl

theorem levelCast_structureMap {n n' : ℕ} (h : n = n') (h' : n + 1 = n' + 1) (t : thomLevel θ n)
    (s : I) : levelCast θ h' (structureMap θ n (t, s)) = structureMap θ n' (levelCast θ h t, s) := by
  subst h
  rfl

theorem oneCopy_symm_copiesStructureMap (n : ℕ) (c : Copies θ 1 n) (s : I) :
    (oneCopy θ (n + 1)).symm (copiesStructureMap θ 1 n (c, s)) =
      structureMap θ n ((oneCopy θ n).symm c, s) := by
  induction c using Quot.ind with
  | mk p =>
    obtain ⟨i, t⟩ := p
    show (if i = 0 then infinity θ (n + 1) else structureMap θ n (t, s)) =
      structureMap θ n (if i = 0 then infinity θ n else t, s)
    split_ifs <;> rfl

theorem oneCopy_symm_infinity (n : ℕ) :
    (oneCopy θ n).symm (copiesInfinity θ 1 n) = infinity θ n := by
  show (if (0 : Fin (1 + 1)) = 0 then infinity θ n else infinity θ n) = infinity θ n
  simp

/-- The loops of one copy are the loops of the Thom space. -/
def oneCopyLoops (m : ℕ) {n n' : ℕ} (h : n = n') :
    Ω^ (Fin m) (Copies θ 1 n) (copiesInfinity θ 1 n) ≃ₜ
      Ω^ (Fin m) (thomLevel θ n') (infinity θ n') where
  toFun f := ⟨(((oneCopy θ n).symm.trans (levelCast θ h) : C(_, _))).comp f.1, fun p hp => by
    show levelCast θ h ((oneCopy θ n).symm (f.1 p)) = _
    rw [f.2 p hp, oneCopy_symm_infinity, levelCast_infinity]⟩
  invFun f := ⟨((((oneCopy θ n).symm.trans (levelCast θ h)).symm : C(_, _))).comp f.1,
    fun p hp => by
      show ((oneCopy θ n).symm.trans (levelCast θ h)).symm (f.1 p) = _
      rw [Homeomorph.symm_apply_eq, f.2 p hp]
      show infinity θ n' = levelCast θ h ((oneCopy θ n).symm (copiesInfinity θ 1 n))
      rw [oneCopy_symm_infinity, levelCast_infinity]⟩
  left_inv f := GenLoop.ext _ _ fun p =>
    ((oneCopy θ n).symm.trans (levelCast θ h)).symm_apply_apply _
  right_inv f := GenLoop.ext _ _ fun p =>
    ((oneCopy θ n).symm.trans (levelCast θ h)).apply_symm_apply _
  continuous_toFun :=
    ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _

/-- For `d = 1` the value at `⟨1⟩` is the infinite loop space `Ω^{∞-1} MTθ(1)`. -/
theorem infiniteLoopGamma_one {X : Type} [TopologicalSpace X]
    (θ : C(X, TopCat.infiniteGrassmannian 1)) :
    Nonempty ((infiniteLoopGamma θ).obj (show SegalGamma from (1 : ℕ)) ≅ infiniteLoop θ) := by
  let e : ∀ m : ℕ, (copiesStages θ 1).obj m ≅ (stages θ).obj m := fun m =>
    TopCat.isoOfHomeo (oneCopyLoops θ m (Nat.add_comm 1 m))
  let η : copiesStages θ 1 ⟶ stages θ := NatTrans.ofSequence (fun m => (e m).hom) fun m => by
    simp only [Functor.ofSequence_map_homOfLE_succ]
    refine ConcreteCategory.hom_ext _ _ fun f => GenLoop.ext _ _ fun p => ?_
    show levelCast θ (Nat.add_comm 1 (m + 1)) ((oneCopy θ (1 + m + 1)).symm
        (copiesStructureMap θ 1 (1 + m) (f.1 (Fin.init p), p (Fin.last m)))) =
      structureMap θ (m + 1)
        (levelCast θ (Nat.add_comm 1 m) ((oneCopy θ (1 + m)).symm (f.1 (Fin.init p))),
          p (Fin.last m))
    rw [oneCopy_symm_copiesStructureMap]
    exact levelCast_structureMap θ _ _ _ _
  exact ⟨HasColimit.isoOfNatIso (NatIso.ofComponents e fun φ => η.naturality φ)⟩

end GMTW.ExtendedSanity

end
