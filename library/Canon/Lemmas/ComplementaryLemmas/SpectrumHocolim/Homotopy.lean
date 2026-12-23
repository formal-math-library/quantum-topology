import Canon.Lemmas.ComplementaryLemmas.SpectrumHocolim.Merge
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Products of chains in a homotopy colimit

Two chains `c : [k] → J` and `c' : [l] → K`, points of their simplices and a point of
`D (B (c 0, c' 0))` for a functor `B : J × K ⥤ L` give a point of the homotopy colimit of `D`.
Applied to a natural transformation, this gives homotopies between maps of homotopy colimits.
-/

open CategoryTheory

universe u

namespace ComplementaryLemmas

namespace spectrumHocolim

variable {L : Type u} [SmallCategory L] {D : L ⥤ OrthogonalSpectrum.{u}} {n : ℕ}

section Points

variable {P Q : Type} [PartialOrder P] [OrderBot P] [Fintype P] [PartialOrder Q] [OrderBot Q]
  [Fintype Q]

theorem weightPoint_congr (F : P ⥤ L) {w w' : stdSimplex ℝ P} (h : w = w')
    {hw : IsChain (· ≤ ·) {p | w p ≠ 0}} (x : (D.obj (F.obj ⊥)).X n) :
    weightPoint F w hw x = weightPoint F w' (h ▸ hw) x := by
  subst h
  rfl

theorem weightPoint_map (F : P ⥤ L) (f : Q →o P) {w : stdSimplex ℝ Q}
    (hw : IsChain (· ≤ ·) {p | w p ≠ 0})
    (hw' : IsChain (· ≤ ·) {p | stdSimplex.map f w p ≠ 0}) (x : (D.obj (F.obj ⊥)).X n) :
    weightPoint F (stdSimplex.map f w) hw' x = weightPoint (D := D) (f.monotone.functor ⋙ F) w hw
      ((D.map (F.map (homOfLE bot_le))).f n x) := by
  obtain ⟨r, σ, u, -, -, hu⟩ := exists_chain w hw
  refine (weightPoint_eq F (θ := f.comp σ) (s := u) ?_ x).trans
    (Eq.trans ?_ (weightPoint_eq (D := D) (f.monotone.functor ⋙ F) hu _).symm)
  · rw [← hu, stdSimplex.map_comp_apply]
    rfl
  · refine congrArg (mk (D := D) ((f.comp σ).monotone.functor ⋙ F) u) ?_
    refine Eq.trans ?_ (map_f_map_f (D := D) _ _ x).symm
    exact congrArg (fun f => (D.map f).f n x) (F.map_comp (homOfLE bot_le) (homOfLE _))

end Points

variable {J : Type*} {K : Type*} [Category* J] [Category* K] {k l : ℕ}

/-- The product of the vertex sets of two simplices. -/
def Grid (k l : ℕ) : Type := Fin (k + 1) × Fin (l + 1)

instance : PartialOrder (Grid k l) := inferInstanceAs (PartialOrder (Fin (k + 1) × Fin (l + 1)))

instance : OrderBot (Grid k l) := inferInstanceAs (OrderBot (Fin (k + 1) × Fin (l + 1)))

instance : Fintype (Grid k l) := inferInstanceAs (Fintype (Fin (k + 1) × Fin (l + 1)))

/-- The diagram on the product of the vertex sets given by two chains. -/
def grid (c : ComposableArrows J k) (c' : ComposableArrows K l) : Grid k l ⥤ J × K :=
  Functor.prod' ((monotone_fst (α := Fin (k + 1)) (β := Fin (l + 1))).functor ⋙ c)
    ((monotone_snd (α := Fin (k + 1)) (β := Fin (l + 1))).functor ⋙ c')

variable (B : J × K ⥤ L)

/-- The point given by two chains, points of their simplices and a point of `D (B (c 0, c' 0))`. -/
noncomputable def gridPoint (c : ComposableArrows J k) (c' : ComposableArrows K l)
    (s : stdSimplex ℝ (Fin (k + 1))) (t : stdSimplex ℝ (Fin (l + 1)))
    (x : (D.obj (B.obj (c.obj 0, c'.obj 0))).X n) : (spectrumHocolim D).X n :=
  weightPoint (D := D) (grid c c' ⋙ B) (merge s t) (merge_chain s t) x

theorem gridPoint_map_left {k' : ℕ} (ρ : Fin (k' + 1) →o Fin (k + 1)) (c : ComposableArrows J k)
    (c' : ComposableArrows K l) (s : stdSimplex ℝ (Fin (k' + 1)))
    (t : stdSimplex ℝ (Fin (l + 1))) (x : (D.obj (B.obj (c.obj 0, c'.obj 0))).X n) :
    gridPoint B c c' (stdSimplex.map ρ s) t x =
      gridPoint (D := D) B (ρ.monotone.functor ⋙ c) c' s t
        ((D.map (B.map (c.map (homOfLE (Fin.zero_le (ρ 0))), 𝟙 (c'.obj 0)))).f n x) := by
  let f : Grid k' l →o Grid k l := OrderHom.prodMap ρ OrderHom.id
  have hw : (merge (stdSimplex.map ρ s) t : stdSimplex ℝ (Grid k l)) =
      stdSimplex.map f (merge s t) := merge_map_left ρ s t
  have hB : (grid c c' ⋙ B).map (homOfLE bot_le : ⊥ ⟶ f ⊥) =
      B.map (c.map (homOfLE (Fin.zero_le (ρ 0))), 𝟙 (c'.obj 0)) :=
    congrArg (fun g : c'.obj 0 ⟶ c'.obj 0 => B.map (X := (c.obj 0, c'.obj 0))
      (Y := (c.obj (ρ 0), c'.obj 0)) (c.map (homOfLE (Fin.zero_le (ρ 0))), g)) (c'.map_id 0)
  refine (weightPoint_congr (D := D) (grid c c' ⋙ B) hw x).trans
    ((weightPoint_map (D := D) (grid c c' ⋙ B) f (merge_chain s t)
      (hw ▸ merge_chain _ _) x).trans ?_)
  exact congrArg (fun g => gridPoint (D := D) B (ρ.monotone.functor ⋙ c) c' s t
    ((D.map g).f n x)) hB

theorem gridPoint_map_right {l' : ℕ} (ρ : Fin (l' + 1) →o Fin (l + 1)) (c : ComposableArrows J k)
    (c' : ComposableArrows K l) (s : stdSimplex ℝ (Fin (k + 1)))
    (t : stdSimplex ℝ (Fin (l' + 1))) (x : (D.obj (B.obj (c.obj 0, c'.obj 0))).X n) :
    gridPoint B c c' s (stdSimplex.map ρ t) x =
      gridPoint (D := D) B c (ρ.monotone.functor ⋙ c') s t
        ((D.map (B.map (𝟙 (c.obj 0), c'.map (homOfLE (Fin.zero_le (ρ 0)))))).f n x) := by
  let f : Grid k l' →o Grid k l := OrderHom.prodMap OrderHom.id ρ
  have hw : (merge s (stdSimplex.map ρ t) : stdSimplex ℝ (Grid k l)) =
      stdSimplex.map f (merge s t) := merge_map_right ρ s t
  have hB : (grid c c' ⋙ B).map (homOfLE bot_le : ⊥ ⟶ f ⊥) =
      B.map (𝟙 (c.obj 0), c'.map (homOfLE (Fin.zero_le (ρ 0)))) :=
    congrArg (fun g : c.obj 0 ⟶ c.obj 0 => B.map (X := (c.obj 0, c'.obj 0))
      (Y := (c.obj 0, c'.obj (ρ 0))) (g, c'.map (homOfLE (Fin.zero_le (ρ 0))))) (c.map_id 0)
  refine (weightPoint_congr (D := D) (grid c c' ⋙ B) hw x).trans
    ((weightPoint_map (D := D) (grid c c' ⋙ B) f (merge_chain s t)
      (hw ▸ merge_chain _ _) x).trans ?_)
  exact congrArg (fun g => gridPoint (D := D) B c (ρ.monotone.functor ⋙ c') s t
    ((D.map g).f n x)) hB

theorem gridPoint_base (c : ComposableArrows J k) (c' : ComposableArrows K l)
    (s : stdSimplex ℝ (Fin (k + 1))) (t : stdSimplex ℝ (Fin (l + 1))) :
    gridPoint B c c' s t ((D.obj (B.obj (c.obj 0, c'.obj 0))).base n) =
      (spectrumHocolim D).base n :=
  (congrArg (mk (D := D) _ _) ((D.map _).f_base n)).trans (mk_base _ _)

theorem continuous_gridPoint (c : ComposableArrows J k) (c' : ComposableArrows K l) :
    Continuous fun p : (stdSimplex ℝ (Fin (k + 1)) × stdSimplex ℝ (Fin (l + 1))) ×
      (D.obj (B.obj (c.obj 0, c'.obj 0))).X n => gridPoint (D := D) B c c' p.1.1 p.1.2 p.2 :=
  continuous_weightPoint (D := D) (grid c c' ⋙ B)
    (Y := (stdSimplex ℝ (Fin (k + 1)) × stdSimplex ℝ (Fin (l + 1))) ×
      (D.obj (B.obj (c.obj 0, c'.obj 0))).X n)
    (w := fun p => merge p.1.1 p.1.2) (x := fun p => p.2) (fun p => merge_chain p.1.1 p.1.2)
    (continuous_merge.comp continuous_fst) continuous_snd

/-- The functor `B (-, b)`. -/
abbrev slice (b : K) : J ⥤ L := Functor.prod' (𝟭 J) ((Functor.const J).obj b) ⋙ B

/-- For a chain of one object the grid is the other chain. -/
theorem gridPoint_zero_right (c : ComposableArrows J k) (e : ComposableArrows K 0)
    (s : stdSimplex ℝ (Fin (k + 1))) (t : stdSimplex ℝ (Fin 1))
    (x : (D.obj (B.obj (c.obj 0, e.obj 0))).X n) :
    gridPoint B c e s t x = mk (D := D) (c ⋙ slice B (e.obj 0)) s x := by
  obtain ⟨b, rfl⟩ := ComposableArrows.mk₀_surjective e
  let θ : Fin (k + 1) →o Grid k 0 := ⟨fun a => (a, 0), fun _ _ h => ⟨h, le_rfl⟩⟩
  refine (weightPoint_eq (D := D) (grid c (ComposableArrows.mk₀ b) ⋙ B) (θ := θ) (s := s)
    (merge_unit s t).symm x).trans ?_
  refine congrArg (mk (D := D) (c ⋙ slice B b) s) ?_
  exact congrFun (congrFun (congrArg MatrixGroupSpectrum.Hom.f ((congrArg D.map
    ((grid c (ComposableArrows.mk₀ b) ⋙ B).map_id ⊥)).trans (D.map_id _))) n) x

theorem act_gridPoint (A : Matrix.orthogonalGroup (Fin n) ℝ) (c : ComposableArrows J k)
    (c' : ComposableArrows K l) (s : stdSimplex ℝ (Fin (k + 1))) (t : stdSimplex ℝ (Fin (l + 1)))
    (x : (D.obj (B.obj (c.obj 0, c'.obj 0))).X n) :
    gridPoint B c c' s t ((D.obj _).act n A x) =
      (spectrumHocolim D).act n A (gridPoint B c c' s t x) :=
  congrArg (mk (D := D) _ _) ((D.map _).f_act n A x)

theorem σ_gridPoint {m p : ℕ} (h : n + m = p) (v : OnePoint (Fin m → ℝ))
    (c : ComposableArrows J k) (c' : ComposableArrows K l) (s : stdSimplex ℝ (Fin (k + 1)))
    (t : stdSimplex ℝ (Fin (l + 1))) (x : (D.obj (B.obj (c.obj 0, c'.obj 0))).X n) :
    gridPoint B c c' s t ((D.obj _).σ n m p h x v) =
      (spectrumHocolim D).σ n m p h (gridPoint B c c' s t x) v :=
  congrArg (mk (D := D) _ _) ((D.map _).f_σ n m p h x v)

section Homotopy

variable {I : Type u} [SmallCategory I] {C : I ⥤ OrthogonalSpectrum.{u}}

variable (B : I × K ⥤ L) (c' : ComposableArrows K l) (s : stdSimplex ℝ (Fin (l + 1)))
  (τ : C ⟶ slice B (c'.obj 0) ⋙ D)

/-- The map of levels given by a bifunctor, a chain in the second variable and a point of its
simplex. -/
noncomputable def gridFun (n : ℕ) : (spectrumHocolim C).X n → (spectrumHocolim D).X n :=
  Level.lift (fun _ c t x => gridPoint (D := D) B c c' t s ((τ.app (c.obj 0)).f n x))
    ((spectrumHocolim D).base n)
    (fun _ _ θ c t x => (gridPoint_map_left (D := D) B θ c c' t s _).trans
      (congrArg (gridPoint (D := D) B (θ.monotone.functor ⋙ c) c' t s)
        (congrFun (congrFun (congrArg MatrixGroupSpectrum.Hom.f
          (τ.naturality (c.map (homOfLE (Fin.zero_le (θ 0)))))) n) x).symm))
    fun _ c t => (congrArg (gridPoint (D := D) B c c' t s)
      ((τ.app (c.obj 0)).f_base n)).trans (gridPoint_base _ _ _ _ _)

theorem gridFun_mk (c : ComposableArrows I k) (t : stdSimplex ℝ (Fin (k + 1)))
    (x : (C.obj (c.obj 0)).X n) : gridFun B c' s τ n (mk c t x) =
      gridPoint (D := D) B c c' t s ((τ.app (c.obj 0)).f n x) := rfl

theorem continuous_gridFun : Continuous fun p : stdSimplex ℝ (Fin (l + 1)) ×
    (spectrumHocolim C).X n => gridFun B c' p.1 τ n p.2 :=
  continuous_prod' continuous_const fun k c =>
    (continuous_gridPoint (D := D) (n := n) B c c').comp
      (f := fun p : stdSimplex ℝ (Fin (l + 1)) × (stdSimplex ℝ (Fin (k + 1)) ×
        (C.obj (c.obj 0)).X n) => ((p.2.1, p.1), (τ.app (c.obj 0)).f n p.2.2))
      (((continuous_fst.comp continuous_snd).prodMk continuous_fst).prodMk
        (((τ.app (c.obj 0)).continuous_f n).comp (continuous_snd.comp continuous_snd)))

/-- The map of homotopy colimits given by a bifunctor, a chain in the second variable and a point
of its simplex. -/
noncomputable def gridMap : spectrumHocolim C ⟶ spectrumHocolim D where
  f := gridFun B c' s τ
  continuous_f n := (continuous_gridFun (n := n) B c' τ).comp (f := fun z => (s, z))
    (continuous_const.prodMk continuous_id)
  f_base _ := rfl
  f_act n A := ind ((spectrumHocolim D).act_base n A).symm fun k c t x => by
    rw [act_mk, gridFun_mk, gridFun_mk, (τ.app (c.obj 0)).f_act n A x]
    exact act_gridPoint (D := D) B A c c' t s ((τ.app (c.obj 0)).f n x)
  f_σ n m k h z v := by
    induction z using ind with
    | h₀ => exact ((spectrumHocolim D).σ_base n m k h v).symm
    | h _ c t x =>
      rw [σ_mk, gridFun_mk, gridFun_mk, (τ.app (c.obj 0)).f_σ n m k h x v]
      exact σ_gridPoint (D := D) B h v c c' t s ((τ.app (c.obj 0)).f n x)

/-- The natural transformation `B (-, b) ⟶ B (-, b')` given by `b ⟶ b'`. -/
abbrev sliceMap (B : I × K ⥤ L) {b b' : K} (g : b ⟶ b') : slice B b ⟶ slice B b' where
  app i := B.map (𝟙 i, g)
  naturality i j f := by
    simp only [Functor.comp_map, ← B.map_comp]
    congr 1
    ext <;> simp

theorem gridMap_vertex (j : Fin (l + 1)) : gridMap B c' (stdSimplex.vertex j) τ =
    map (slice B (c'.obj j)) (τ ≫ Functor.whiskerRight
      (sliceMap B (c'.map (homOfLE (Fin.zero_le j)))) D) :=
  hom_ext fun n k c t x => by
    have h := gridPoint_map_right (D := D) B (OrderHom.const (Fin (0 + 1)) j) c c' t
      (stdSimplex.vertex 0) ((τ.app (c.obj 0)).f n x)
    rw [stdSimplex.map_vertex] at h
    exact h.trans (gridPoint_zero_right (D := D) B c _ t _ _)

variable {α β : I ⥤ L}

theorem map_congr {α' : I ⥤ L} (h : α = α') {τ : C ⟶ α ⋙ D} {τ' : C ⟶ α' ⋙ D}
    (hτ : ∀ i, HEq (τ.app i) (τ'.app i)) : map α τ = map α' τ' := by
  subst h
  exact congrArg (map α) (NatTrans.ext (funext fun i => eq_of_heq (hτ i)))

/-- The functor `I × [1] ⥤ L` given by a natural transformation. -/
abbrev cylinder (η : α ⟶ β) : I × Fin 2 ⥤ L :=
  CategoryTheory.Functor.uncurry.obj (ComposableArrows.mk₁ η).flip

theorem slice_cylinder (η : α ⟶ β) :
    slice (cylinder η) 0 = α ∧ slice (cylinder η) 1 = β :=
  ⟨Functor.hext (fun _ => rfl) fun _ j f => heq_of_eq ((congrArg (fun g => α.map f ≫
      NatTrans.app g j) ((ComposableArrows.mk₁ η).map_id 0)).trans (Category.comp_id _)),
    Functor.hext (fun _ => rfl) fun _ j f => heq_of_eq ((congrArg (fun g => β.map f ≫
      NatTrans.app g j) ((ComposableArrows.mk₁ η).map_id 1)).trans (Category.comp_id _))⟩

/-- A natural transformation of index functors gives a homotopy. -/
theorem exists_homotopy (η : α ⟶ β) (τ : C ⟶ α ⋙ D) :
    ∃ H : stdSimplex ℝ (Fin 2) → (spectrumHocolim C ⟶ spectrumHocolim D),
      (∀ n, Continuous fun p : stdSimplex ℝ (Fin 2) × (spectrumHocolim C).X n => (H p.1).f n p.2) ∧
      H (stdSimplex.vertex 0) = map α τ ∧
      H (stdSimplex.vertex 1) = map β (τ ≫ Functor.whiskerRight η D) := by
  let τ' : C ⟶ slice (cylinder η) ((𝟭 (Fin 2)).obj 0) ⋙ D :=
    { app := τ.app
      naturality := fun i j f => (τ.naturality f).trans (congrArg (fun g => τ.app i ≫ D.map g)
        ((congrArg (fun g => α.map f ≫ NatTrans.app g j)
          ((ComposableArrows.mk₁ η).map_id 0)).trans (Category.comp_id _)).symm) }
  refine ⟨fun s => gridMap (cylinder η) (𝟭 (Fin 2)) s τ', fun n =>
    continuous_gridFun (cylinder η) (𝟭 (Fin 2)) τ', ?_, ?_⟩
  · refine (gridMap_vertex (cylinder η) (𝟭 (Fin 2)) τ' 0).trans
      (map_congr (slice_cylinder η).1 fun i => heq_of_eq ?_)
    exact (congrArg (τ.app i ≫ ·) ((congrArg D.map ((cylinder η).map_id (i, 0))).trans
      (D.map_id _))).trans (Category.comp_id _)
  · refine (gridMap_vertex (cylinder η) (𝟭 (Fin 2)) τ' 1).trans
      (map_congr (slice_cylinder η).2 fun i => heq_of_eq ?_)
    exact congrArg (fun g => τ.app i ≫ D.map g) ((congrArg (· ≫ η.app i) (α.map_id i)).trans
      (Category.id_comp _))

/-- If `e` is terminal, the inclusion of the term at `e` is a homotopy equivalence of spectra. -/
theorem inclusion_homotopyEquiv {e : L} (he : Limits.IsTerminal e) :
    ∃ r : spectrumHocolim D ⟶ D.obj e, inclusion D e ≫ r = 𝟙 (D.obj e) ∧
      ∃ H : stdSimplex ℝ (Fin 2) → (spectrumHocolim D ⟶ spectrumHocolim D),
        (∀ n, Continuous fun p : stdSimplex ℝ (Fin 2) × (spectrumHocolim D).X n =>
          (H p.1).f n p.2) ∧
        H (stdSimplex.vertex 0) = 𝟙 (spectrumHocolim D) ∧
        H (stdSimplex.vertex 1) = r ≫ inclusion D e := by
  let s : D ⟶ (Functor.const L).obj (D.obj e) :=
    { app := fun j => D.map (he.from j)
      naturality := fun i j f => by
        rw [← D.map_comp, he.comp_from]
        exact (Category.comp_id _).symm }
  refine ⟨desc s, ?_, ?_⟩
  · rw [inclusion_desc]
    exact (congrArg D.map (he.hom_ext _ _)).trans (D.map_id e)
  · let η : 𝟭 L ⟶ (Functor.const L).obj e :=
      { app := he.from
        naturality := fun _ _ _ => he.hom_ext _ _ }
    obtain ⟨H, hc, h₀, h₁⟩ := exists_homotopy (D := D) η D.leftUnitor.inv
    refine ⟨H, hc, h₀.trans map_id, h₁.trans (hom_ext fun n k c t x => ?_)⟩
    have h := mk_simplex (D := D) (OrderHom.const (Fin (k + 1)) (0 : Fin (0 + 1)))
      (ComposableArrows.mk₀ e) t ((D.map (he.from (c.obj 0))).f n x)
    refine Eq.trans ?_ (h.symm.trans (mk_zero (D := D) _ _ _))
    refine congrArg (mk (D := D) (c ⋙ (Functor.const L).obj e) t) ?_
    exact (congrFun (congrFun (congrArg MatrixGroupSpectrum.Hom.f (D.map_id e)) n) _).symm

end Homotopy

end spectrumHocolim

end ComplementaryLemmas
