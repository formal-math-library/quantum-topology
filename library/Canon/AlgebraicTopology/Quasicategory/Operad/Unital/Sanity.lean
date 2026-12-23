import Canon.AlgebraicTopology.Quasicategory.Operad.Unital

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

noncomputable section

namespace OperadUnitalSanity

/-- A trivial fibration to the point has a vertex (lift against `∅ ⟶ Δ[0]`). -/
theorem nonempty_of_trivialFibrations {Y : SSet.{u}} (h : trivialFibrations (toUnit Y)) :
    Nonempty (Y _⦋0⦌) := by
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to Y) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (toUnit Y) (toUnit Δ[0]) := ⟨CartesianMonoidalCategory.toUnit_unique _ _⟩
  exact ⟨yonedaEquiv sq.lift⟩

/-- A vertex of `homSpace X a b` gives an edge `a → b` of `X`. -/
theorem exists_edge_of_homSpace {X : SSet.{u}} {a b : X _⦋0⦌} (h : (homSpace X a b) _⦋0⦌) :
    ∃ e : X _⦋1⦌, X.δ 1 e = a ∧ X.δ 0 e = b := by
  unfold homSpace at h
  let x := yonedaEquiv.symm h
  have hm : const (yonedaEquiv (x ≫ pullback.fst _ _)) = x ≫ pullback.fst _ _ := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hE (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      const v ≫ lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) =
        x ≫ pullback.fst _ _ ≫ lift (const v) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, Category.comp_id, comp_const]
    · simp only [Category.assoc, lift_snd, Category.comp_id, comp_const]
      exact hm
  have hw := x ≫= pullback.condition
  have h0 := hw =≫ fst _ _
  have h1 := hw =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
  refine ⟨yonedaEquiv (lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) ≫
    (ihom.ev Δ[1]).app X), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, reassoc_of% (hE _), h0,
      yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, reassoc_of% (hE _), h1,
      yonedaEquiv_const]

/-- Identities are categorical equivalences. -/
theorem isCategoricalEquivalence_id (X : SSet.{u}) : IsCategoricalEquivalence (𝟙 X) := by
  intro A
  rw [show A.hoEHomMap (𝟙 X) = 𝟭 _ by
    simp only [hoEHomMap, eHomWhiskerLeft_id, CategoryTheory.Functor.map_id,
      Cat.Hom.id_toFunctor]]
  infer_instance

/-- `false ↦ ⟨0⟩`, `true ↦ ⟨1⟩`. -/
def boolColour : Discrete Bool ⥤ FinPointed := Discrete.functor fun b => FinPointed.of (cond b 1 0)

/-- `N(Disc Bool) ⟶ N(Fin∗)`, the nerve of `boolColour`. -/
def boolOver : nerve (Discrete Bool) ⟶ finPointedNerve.{0} where
  app _ := ↾fun x => ULift.up (x ⋙ boolColour)
  naturality _ _ _ := rfl

open SimplicialCategory in
/-- Isomorphisms of simplicial sets are categorical equivalences. -/
theorem isCategoricalEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsCategoricalEquivalence f := fun A => by
  have : IsIso (eHomWhiskerLeft SSet A f) :=
    ⟨eHomWhiskerLeft SSet A (inv f),
      by rw [← eHomWhiskerLeft_comp, IsIso.hom_inv_id, eHomWhiskerLeft_id],
      by rw [← eHomWhiskerLeft_comp, IsIso.inv_hom_id, eHomWhiskerLeft_id]⟩
  exact (Cat.equivOfIso (asIso (hoFunctor.map (eHomWhiskerLeft SSet A f)))).isEquivalence_functor

/-- Identities of `Fin∗` are inert. -/
theorem inert_id (a : FinPointed) : FinPointed.inert (𝟙 a) :=
  fun j => ⟨some j, rfl, fun _ h => h⟩

/-- Inert maps of `Fin∗` are closed under composition. -/
theorem inert_comp {a b c : FinPointed} {f : a ⟶ b} {g : b ⟶ c} (hf : FinPointed.inert f)
    (hg : FinPointed.inert g) : FinPointed.inert (f ≫ g) := by
  intro j
  obtain ⟨y, hy, hy'⟩ := hg j
  rcases y with _ | k
  · exact absurd (g.hom.map_point.symm.trans hy) (by simp)
  obtain ⟨x, hx, hx'⟩ := hf k
  refine ⟨x, ?_, fun x' h => hx' x' (hy' _ h)⟩
  change g.hom.toFun (f.hom.toFun x) = some j
  rw [hx, hy]

/-- If `f` and `f ≫ g` are inert, so is `g`. -/
theorem inert_of_comp {a b c : FinPointed} {f : a ⟶ b} {g : b ⟶ c} (hf : FinPointed.inert f)
    (hfg : FinPointed.inert (f ≫ g)) : FinPointed.inert g := by
  intro j
  obtain ⟨x, hx, hx'⟩ := hfg j
  refine ⟨f.hom.toFun x, hx, fun y hy => ?_⟩
  rcases y with _ | k
  · exact absurd (g.hom.map_point.symm.trans hy) (by simp)
  obtain ⟨x', hx'', -⟩ := hf k
  have : x' = x := hx' x' (by change g.hom.toFun (f.hom.toFun x') = _; rw [hx'']; exact hy)
  rw [← hx'', this]

/-- `ρⁱ(y) = 1` exactly when `y = i`. -/
theorem bind_proj_eq {n : ℕ} (y : Option (Fin n)) (i : Fin n) :
    (y.bind fun j => if j = i then some (0 : Fin 1) else none) = some 0 ↔ y = some i := by
  rcases y with _ | k <;> simp

/-- `f : ⟨a⟩ → ⟨n⟩` is inert if every `f ≫ ρⁱ` is inert. -/
theorem inert_of_comp_proj {a : FinPointed} {n : ℕ} {f : a ⟶ FinPointed.of n}
    (h : ∀ i, FinPointed.inert (f ≫ FinPointed.proj n i)) : FinPointed.inert f := by
  intro j
  obtain ⟨x, hx, hx'⟩ := h j 0
  refine ⟨x, (bind_proj_eq _ _).1 hx, fun x' h' => hx' x' ((bind_proj_eq _ _).2 h')⟩

/-- The maps `ρⁱ : ⟨n⟩ → ⟨1⟩` are inert. -/
theorem inert_proj (n : ℕ) (i : Fin n) : FinPointed.inert (FinPointed.proj n i) := by
  intro j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact ⟨some i, (bind_proj_eq _ _).2 rfl, fun y hy => (bind_proj_eq _ _).1 hy⟩

/-- `Triv^⊗ ⊆ N(Fin∗)`, the simplices all of whose arrows are inert. -/
def trivSub : (finPointedNerve.{u}).Subcomplex where
  obj n := {s | ∀ (i j : Fin (n.unop.len + 1)) (h : i ≤ j),
    FinPointed.inert (s.down.map (homOfLE h))}
  map g _ hs _ _ h := hs _ _ (g.unop.toOrderHom.monotone h)

/-- `{⟨0⟩} ⊆ N(Fin∗)`, the simplices all of whose vertices are `⟨0⟩`. -/
def zeroSub : (finPointedNerve.{u}).Subcomplex where
  obj _ := {s | ∀ i, s.down.obj i = FinPointed.of 0}
  map _ _ hs _ := hs _

/-- `{⟨0⟩} ⊆ Triv^⊗`. -/
theorem zeroSub_le_trivSub : zeroSub.{u} ≤ trivSub.{u} := by
  intro _ s hs _ j _ k
  exact (Fin.cast (hs j) k).elim0

/-- An edge of `N(Fin∗)` lies in `Triv^⊗` iff it is inert. -/
theorem mem_trivSub_one (x : finPointedNerve.{u} _⦋1⦌) :
    x ∈ trivSub.obj (op ⦋1⦌) ↔ FinPointed.inert x.down.hom := by
  refine ⟨fun h => h 0 1 (by decide), fun h i j hij => ?_⟩
  rcases hij.lt_or_eq with hij | rfl
  · have hi := i.isLt
    have hj := j.isLt
    have hl := Fin.lt_def.1 hij
    simp only [unop_op, SimplexCategory.len_mk] at hi hj
    obtain rfl : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    obtain rfl : j = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
    exact h
  · rw [show x.down.map (homOfLE hij) = 𝟙 _ from x.down.map_id i]
    exact inert_id _

/-- A simplex of `N(Fin∗)` lying in a subcomplex, as a map into it. -/
def liftOfMem (S : (finPointedNerve.{u}).Subcomplex) {m : ℕ} (s : finPointedNerve.{u} _⦋m⦌)
    (h : s ∈ S.obj (op ⦋m⦌)) : Δ[m] ⟶ S :=
  Subcomplex.lift (yonedaEquiv.symm s) (by
    rw [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply, Subcomplex.ofSimplex_le_iff]
    exact h)

/-- `liftOfMem` lies over the simplex. -/
theorem liftOfMem_ι (S : (finPointedNerve.{u}).Subcomplex) {m : ℕ} (s : finPointedNerve.{u} _⦋m⦌)
    (h : s ∈ S.obj (op ⦋m⦌)) : liftOfMem S s h ≫ S.ι = yonedaEquiv.symm s := rfl

/-- A square into a subcomplex of `N(Fin∗)` over a simplex in it has a lift. -/
theorem hasLift_of_mem (S : (finPointedNerve.{u}).Subcomplex) {A : SSet.{u}} {m : ℕ}
    {j : A ⟶ Δ[m]} {σ : A ⟶ S} {s : finPointedNerve.{u} _⦋m⦌}
    (sq : CommSq σ j S.ι (yonedaEquiv.symm s)) (h : s ∈ S.obj (op ⦋m⦌)) : sq.HasLift :=
  ⟨⟨{ l := liftOfMem S s h
      fac_left := by rw [← cancel_mono S.ι, Category.assoc, liftOfMem_ι, ← sq.w]
      fac_right := liftOfMem_ι _ _ _ }⟩⟩

/-- A map of subcomplexes over `τ` sends simplices of the source into the target. -/
theorem app_mem {X Y : SSet.{u}} {S : X.Subcomplex} {B : Y.Subcomplex} {σ : (B : SSet.{u}) ⟶ S}
    {τ : Y ⟶ X} (w : σ ≫ S.ι = B.ι ≫ τ) {d : SimplexCategoryᵒᵖ} (t : Y.obj d)
    (ht : t ∈ B.obj d) : τ.app d t ∈ S.obj d := by
  have e : τ.app d t = (σ.app d ⟨t, ht⟩).1 := (congrArg (fun φ => φ.app d ⟨t, ht⟩) w).symm
  rw [e]
  exact (σ.app d _).2

/-- The degenerate edge `{a, a}` lies in every horn of dimension `≥ 2`. -/
theorem card_le_of_eq {m : ℕ} (k a : Fin (m + 3)) : Finset.card {k, a, a} ≤ m + 2 := by
  rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self a)]
  exact Finset.card_le_two.trans (by omega)

/-- A simplex whose horn lies in `{⟨0⟩}` lies in `{⟨0⟩}`. -/
theorem mem_zeroSub_of_horn {n : ℕ} {k : Fin (n + 3)}
    {σ : (Λ[n + 2, k] : SSet.{u}) ⟶ zeroSub.{u}} {s : finPointedNerve.{u} _⦋n + 2⦌}
    (w : σ ≫ zeroSub.ι = Λ[n + 2, k].ι ≫ yonedaEquiv.symm s) : s ∈ zeroSub.obj (op ⦋n + 2⦌) :=
  fun a => app_mem w _ (horn.edge (n + 2) k a a le_rfl (card_le_of_eq k a)).2 0

/-- A simplex whose boundary lies in `{⟨0⟩}` lies in `{⟨0⟩}`. -/
theorem mem_zeroSub_of_boundary {k : ℕ} {σ : (∂Δ[k + 1] : SSet.{u}) ⟶ zeroSub.{u}}
    {s : finPointedNerve.{u} _⦋k + 1⦌} (w : σ ≫ zeroSub.ι = ∂Δ[k + 1].ι ≫ yonedaEquiv.symm s) :
    s ∈ zeroSub.obj (op ⦋k + 1⦌) :=
  fun a => app_mem w (stdSimplex.const (k + 1) a (op ⦋0⦌))
    (by rw [boundary_obj_eq_univ 0 (k + 1)]; trivial) 0

/-- Every edge of `{⟨0⟩}` is coCartesian. -/
theorem isCocartesianEdge_zeroSub (e : (zeroSub.{u} : SSet.{u}) _⦋1⦌) :
    IsCocartesianEdge zeroSub.ι e := by
  intro n σ τ _ sq
  obtain ⟨s, rfl⟩ := yonedaEquiv.symm.surjective τ
  exact hasLift_of_mem _ sq (mem_zeroSub_of_horn sq.w)

/-- The object of the vertex `⟨n⟩`. -/
theorem obj_zero_eq {x : finPointedNerve.{u} _⦋0⦌} {n : ℕ} (h : x = finStarVertex n) :
    x.down.obj 0 = FinPointed.of n := by
  subst h; rfl

/-- `{⟨0⟩} ⊆ N(Fin∗)` is an ∞-operad. -/
theorem isInfinityOperad_zeroSub : IsInfinityOperad zeroSub.{u}.ι := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ _ _ ⟨i, -, -⟩
    refine ⟨fun {_ τ} sq => ?_⟩
    obtain ⟨s, rfl⟩ := yonedaEquiv.symm.surjective τ
    exact hasLift_of_mem _ sq (mem_zeroSub_of_horn sq.w)
  · intro x g hg hx
    have h0 : g.down.obj 0 = FinPointed.of 0 :=
      (congrArg (fun t : finPointedNerve.{u} _⦋0⦌ => t.down.obj 0) hx).trans (x.2 0)
    have h1 : g.down.obj 1 = FinPointed.of 0 := by
      by_contra hne
      obtain ⟨y, hy, -⟩ := hg ⟨0, Nat.pos_of_ne_zero hne⟩
      rcases y with _ | t
      · exact absurd (g.down.hom.hom.map_point.symm.trans hy) (by simp)
      · exact (Fin.cast h0 t).elim0
    refine ⟨⟨g, fun i => ?_⟩, Subtype.ext hx, rfl, isCocartesianEdge_zeroSub _⟩
    fin_cases i
    · exact h0
    · exact h1
  · intro n x e hx _
    obtain rfl : n = 0 := (obj_zero_eq hx).symm.trans (x.2 0)
    intro k ω₀ σ τ₀ τ _ _ _ hb _ _
    obtain ⟨s₀, rfl⟩ := yonedaEquiv.symm.surjective τ₀
    have hm := mem_zeroSub_of_boundary hb.symm
    refine ⟨liftOfMem _ s₀ hm, ?_, liftOfMem_ι _ _ _, fun i => i.elim0⟩
    rw [← cancel_mono zeroSub.ι, Category.assoc, liftOfMem_ι, hb]
  · intro n c hc
    rcases n with _ | n
    · exact ⟨⟨finStarVertex 0, fun _ => rfl⟩, Fin.elim0, rfl, fun i => i.elim0⟩
    · exact absurd ((obj_zero_eq (hc 0)).symm.trans ((c 0).2 0)) Nat.one_ne_zero

/-- The colourless ∞-operad `{⟨0⟩} ⊆ N(Fin∗)`, the pointed-objects operad of `Triv^⊗`. -/
def zeroOperad : InfinityOperad.{u} where
  toSSet := zeroSub.{u}
  proj := zeroSub.ι
  isInfinityOperad := isInfinityOperad_zeroSub

/-- A simplex all of whose arrows `a → b`, `a < b`, are inert lies in `Triv^⊗`. -/
theorem mem_trivSub_of_arrows {m : ℕ} (s : finPointedNerve.{u} _⦋m⦌)
    (h : ∀ a b (hab : a < b), FinPointed.inert (s.down.map (homOfLE hab.le))) :
    s ∈ trivSub.obj (op ⦋m⦌) := by
  intro a b hab
  rcases hab.lt_or_eq with hab | rfl
  · exact h a b hab
  · rw [show s.down.map (homOfLE hab) = 𝟙 _ from s.down.map_id a]
    exact inert_id _

/-- An arrow of a simplex whose edge lies in `Triv^⊗` is inert. -/
theorem inert_arrow_of_mem {m : ℕ} {s : finPointedNerve.{u} _⦋m⦌} {a b : Fin (m + 1)}
    (hab : a ≤ b) (h : (yonedaEquiv.symm s).app _ (stdSimplex.edge m a b hab) ∈
      trivSub.obj (op ⦋1⦌)) : FinPointed.inert (s.down.map (homOfLE hab)) :=
  (mem_trivSub_one _).1 h

/-- The arrow `0 → 2` of a 2-simplex of `N(Fin∗)` is the composite. -/
theorem arrow_comp {s : finPointedNerve.{u} _⦋2⦌} :
    s.down.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
      s.down.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
        s.down.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) := by
  exact s.down.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    (homOfLE (by decide : (1 : Fin 3) ≤ 2))

/-- A 2-simplex with its three arrows inert lies in `Triv^⊗`. -/
theorem mem_trivSub_two {s : finPointedNerve.{u} _⦋2⦌}
    (h01 : FinPointed.inert (s.down.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))))
    (h12 : FinPointed.inert (s.down.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))))
    (h02 : FinPointed.inert (s.down.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)))) :
    s ∈ trivSub.obj (op ⦋2⦌) := by
  refine mem_trivSub_of_arrows _ ?_
  intro a b hab
  fin_cases a <;> fin_cases b
  all_goals try exact h01
  all_goals try exact h12
  all_goals try exact h02
  all_goals exact absurd hab (by decide)

/-- A simplex of dimension `≥ 3` whose horn lies in `Triv^⊗` lies in `Triv^⊗`. -/
theorem mem_trivSub_of_horn {n : ℕ} {k : Fin (n + 4)}
    {σ : (Λ[n + 3, k] : SSet.{u}) ⟶ trivSub.{u}} {s : finPointedNerve.{u} _⦋n + 3⦌}
    (w : σ ≫ trivSub.ι = Λ[n + 3, k].ι ≫ yonedaEquiv.symm s) : s ∈ trivSub.obj (op ⦋n + 3⦌) :=
  mem_trivSub_of_arrows _ fun a b hab => inert_arrow_of_mem hab.le
    (app_mem w _ (horn.edge (n + 3) k a b hab.le (Finset.card_le_three.trans (by omega))).2)

/-- A simplex of dimension `≥ 2` whose boundary lies in `Triv^⊗` lies in it. -/
theorem mem_trivSub_of_boundary {k : ℕ} {σ : (∂Δ[k + 2] : SSet.{u}) ⟶ trivSub.{u}}
    {s : finPointedNerve.{u} _⦋k + 2⦌} (w : σ ≫ trivSub.ι = ∂Δ[k + 2].ι ≫ yonedaEquiv.symm s) :
    s ∈ trivSub.obj (op ⦋k + 2⦌) :=
  mem_trivSub_of_arrows _ fun a b hab => inert_arrow_of_mem hab.le
    (app_mem w _ (by rw [boundary_obj_eq_univ 1 (k + 2)]; trivial))

/-- The arrows `0 → 1`, `1 → 2`, `0 → 2` of a horn `Λ[2, k] ⟶ Triv^⊗` in the horn. -/
theorem inert_of_horn_two {k : Fin 3} {σ : (Λ[2, k] : SSet.{u}) ⟶ trivSub.{u}}
    {s : finPointedNerve.{u} _⦋2⦌} (w : σ ≫ trivSub.ι = Λ[2, k].ι ≫ yonedaEquiv.symm s)
    (a b : Fin 3) (hab : a ≤ b) (H : Finset.card {k, a, b} ≤ 2) :
    FinPointed.inert (s.down.map (homOfLE hab)) :=
  inert_arrow_of_mem hab (app_mem w _ (horn.edge 2 k a b hab H).2)

/-- Every edge of `Triv^⊗` is coCartesian. -/
theorem isCocartesianEdge_trivSub (e : (trivSub.{u} : SSet.{u}) _⦋1⦌) :
    IsCocartesianEdge trivSub.ι e := by
  intro n σ τ _ sq
  obtain ⟨s, rfl⟩ := yonedaEquiv.symm.surjective τ
  refine hasLift_of_mem _ sq ?_
  rcases n with _ | n
  · have h01 := inert_of_horn_two sq.w 0 1 (by decide) (by decide)
    have h02 := inert_of_horn_two sq.w 0 2 (by decide) (by decide)
    exact mem_trivSub_two h01 (inert_of_comp h01 (arrow_comp ▸ h02)) h02
  · exact mem_trivSub_of_horn sq.w

/-- `mk₁` is injective on arrows. -/
theorem mk₁_inj {a b : FinPointed} {f f' : a ⟶ b}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ f') : f = f' :=
  eq_of_heq (congr_arg_heq (fun F : ComposableArrows FinPointed 1 => F.hom) h)

/-- The `k = 0` case of the Segal condition for `Triv^⊗`: an arrow `f : ⟨a⟩ → ⟨n⟩` all of
whose composites with the `ρⁱ` are inert is inert, read off from the 2-simplices `τ i`. -/
theorem inert_of_legs {n : ℕ} {a₀ : FinPointed} {f₀ : a₀ ⟶ FinPointed.of n}
    (t : Fin n → finPointedNerve.{u} _⦋2⦌)
    (E2 : ∀ i, finPointedNerve.δ 2 (t i) = ULift.up (ComposableArrows.mk₁ f₀))
    (E12 : ∀ i, (yonedaEquiv.symm (t i)).app _ (stdSimplex.edge 2 1 2 (by decide)) =
      finStarEdge (FinPointed.proj n i))
    (I02 : ∀ i, FinPointed.inert ((t i).down.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)))) :
    FinPointed.inert f₀ := by
  refine inert_of_comp_proj fun i => ?_
  have e2 := E2 i
  have e12 := E12 i
  have i02 := I02 i
  generalize t i = t' at e2 e12 i02
  rcases t' with ⟨t'⟩
  obtain ⟨a, b, c, f, g, rfl⟩ := ComposableArrows.mk₂_surjective t'
  have e2' : ComposableArrows.mk₁ f = ComposableArrows.mk₁ f₀ := by
    have := congrArg ULift.down e2
    rwa [show (finPointedNerve.δ 2 (ULift.up (ComposableArrows.mk₂ f g))).down =
      (nerve FinPointed).δ 2 (ComposableArrows.mk₂ f g) from rfl, nerve.δ₂_two] at this
  obtain rfl : a = a₀ := congrArg (fun F => F.obj 0) e2'
  obtain rfl : b = FinPointed.of n := congrArg (fun F => F.obj 1) e2'
  obtain rfl : c = FinPointed.of 1 :=
    congrArg (fun F : finPointedNerve.{u} _⦋1⦌ => F.down.obj 1) e12
  obtain rfl := mk₁_inj e2'
  obtain rfl : g = FinPointed.proj _ i :=
    eq_of_heq (congr_arg_heq (fun F : finPointedNerve.{u} _⦋1⦌ => F.down.hom) e12)
  exact i02

/-- `Triv^⊗ ⊆ N(Fin∗)` is an ∞-operad. -/
theorem isInfinityOperad_trivSub : IsInfinityOperad trivSub.{u}.ι := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ hh
    obtain @⟨n, i, h0, hn⟩ := hh
    refine ⟨fun {_ τ} sq => ?_⟩
    obtain ⟨s, rfl⟩ := yonedaEquiv.symm.surjective τ
    refine hasLift_of_mem _ sq ?_
    rcases n with _ | n
    · obtain rfl : i = 1 := by
        rw [Fin.lt_def] at h0 hn
        exact Fin.ext (by simp only [Fin.val_last, Fin.val_zero] at h0 hn; simp; omega)
      have h01 := inert_of_horn_two sq.w 0 1 (by decide) (by decide)
      have h12 := inert_of_horn_two sq.w 1 2 (by decide) (by decide)
      exact mem_trivSub_two h01 h12 (by rw [arrow_comp]; exact inert_comp h01 h12)
    · exact mem_trivSub_of_horn sq.w
  · intro x g hg hx
    exact ⟨⟨g, (mem_trivSub_one g).2 hg⟩, Subtype.ext hx, rfl, isCocartesianEdge_trivSub _⟩
  · intro n x e hx he k ω₀ σ τ₀ τ hxv hev _ hb hτ hf
    obtain ⟨s₀, rfl⟩ := yonedaEquiv.symm.surjective τ₀
    have w : ∀ i, σ i ≫ trivSub.ι =
        Λ[k + 2, Fin.last (k + 2)].ι ≫ yonedaEquiv.symm (SSet.yonedaEquiv (τ i)) := fun i => by
      rw [Equiv.symm_apply_apply]; exact (hτ i).symm
    have E2 : ∀ i, finPointedNerve.δ (Fin.last (k + 2)) (SSet.yonedaEquiv (τ i)) = s₀ := fun i => by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      exact (congrArg yonedaEquiv (hf i)).trans (Equiv.apply_symm_apply _ _)
    have hs₀ : s₀ ∈ trivSub.obj (op ⦋k + 1⦌) := by
      rcases k with _ | k
      · refine (mem_trivSub_one s₀).2 ?_
        let v : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
          ⟨stdSimplex.obj₀Equiv.symm 1, by rw [boundary_obj_eq_univ 0 1]; trivial⟩
        have hv := congrArg (fun φ => φ.app _ v) hb
        have hn : s₀.down.obj 1 = FinPointed.of n :=
          obj_zero_eq ((hv.trans (congrArg (fun y => trivSub.ι.app _ y) (hxv v rfl))).trans hx)
        rcases s₀ with ⟨s₀⟩
        obtain ⟨a₀, b₀, f₀, rfl⟩ := ComposableArrows.mk₁_surjective s₀
        obtain rfl : b₀ = FinPointed.of n := hn
        refine inert_of_legs (fun i => SSet.yonedaEquiv (τ i)) E2 (fun i => ?_)
          (fun i => inert_of_horn_two (w i) 0 2 (by decide) (by decide))
        have h1 := congrArg (fun φ => φ.app _ (horn.edge (0 + 2) (Fin.last (0 + 2))
          (Fin.last (0 + 1)).castSucc (Fin.last (0 + 2)) (Fin.le_last _) (by decide))) (hτ i)
        rw [Equiv.symm_apply_apply]
        exact h1.trans ((congrArg (fun y => trivSub.ι.app _ y) (hev i)).trans (he i).2.1)
      · exact mem_trivSub_of_boundary hb.symm
    have hsi : ∀ i, SSet.yonedaEquiv (τ i) ∈ trivSub.obj (op ⦋k + 2⦌) := fun i => by
      rcases k with _ | k
      · have h01 : FinPointed.inert ((SSet.yonedaEquiv (τ i)).down.map
            (homOfLE (by decide : (0 : Fin 3) ≤ 1))) := by
          rw [← E2 i] at hs₀
          exact (mem_trivSub_one _).1 hs₀
        exact mem_trivSub_two h01 (inert_of_horn_two (w i) 1 2 (by decide) (by decide))
          (inert_of_horn_two (w i) 0 2 (by decide) (by decide))
      · exact mem_trivSub_of_horn (w i)
    refine ⟨liftOfMem _ s₀ hs₀, ?_, liftOfMem_ι _ _ _, fun i =>
      ⟨liftOfMem _ _ (hsi i), ?_, ?_, ?_⟩⟩
    · rw [← cancel_mono trivSub.ι, Category.assoc, liftOfMem_ι, hb]
    · rw [← cancel_mono trivSub.ι, Category.assoc, liftOfMem_ι, Equiv.symm_apply_apply, hτ i]
    · rw [liftOfMem_ι, Equiv.symm_apply_apply]
    · rw [← cancel_mono trivSub.ι, Category.assoc, liftOfMem_ι, liftOfMem_ι,
        Equiv.symm_apply_apply, hf i]
  · intro n c hc
    refine ⟨⟨finStarVertex n, mem_trivSub_of_arrows _ fun a b hab => ?_⟩,
      fun i => ⟨finStarEdge (FinPointed.proj n i), (mem_trivSub_one _).2 (inert_proj n i)⟩, rfl,
      fun i => ⟨Subtype.ext (ULift.ext _ _ (ComposableArrows.ext₀ rfl)),
        Subtype.ext (Eq.trans (b := finStarVertex 1) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
          (hc i).symm), rfl,
        isCocartesianEdge_trivSub _⟩⟩
    exact absurd hab (by fin_cases a; fin_cases b; decide)

/-- The trivial ∞-operad `Triv^⊗ ⊆ N(Fin∗)` (HA Example 2.1.1.20): the inert arrows. -/
def trivOperad : InfinityOperad.{u} where
  toSSet := trivSub.{u}
  proj := trivSub.ι
  isInfinityOperad := isInfinityOperad_trivSub

/-- No map `⟨0⟩ → ⟨1⟩` is inert. -/
theorem not_inert_zero_one {a b : FinPointed} (f : a ⟶ b) (ha : a = FinPointed.of 0)
    (hb : b = FinPointed.of 1) : ¬ FinPointed.inert f := by
  intro h
  obtain ⟨y, hy, -⟩ := h (Fin.cast hb.symm 0)
  rcases y with _ | t
  · exact absurd (f.hom.map_point.symm.trans hy) (by simp)
  · exact (Fin.cast ha t).elim0

/-- The endpoints of an edge of `N(Fin∗)`. -/
theorem obj_eq_of_δ {x : finPointedNerve.{u} _⦋1⦌} {i : Fin 2} {n : ℕ}
    (h : finPointedNerve.δ i x = finStarVertex n) : x.down.obj (1 - i) = FinPointed.of n := by
  have := obj_zero_eq h
  fin_cases i <;> exact this

/-- Characterisation (easy half of HA Proposition 2.3.1.4): if every vertex over `⟨0⟩` is an
initial object of `O^⊗`, then `O^⊗` is unital. -/
theorem isUnitalInfinityOperad_of_isHomInitial {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    (h : ∀ x₀ : O _⦋0⦌, p.app _ x₀ = finStarVertex 0 → IsHomInitial O x₀) :
    IsUnitalInfinityOperad p :=
  fun x₀ y hx _ => h x₀ hx y

/-- Characterisation: in a unital `O^⊗` every colour `Y` receives a nullary operation, an edge
`X₀ → Y` from each vertex `X₀` over `⟨0⟩`. -/
theorem exists_nullary_of_isUnitalInfinityOperad {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    (h : IsUnitalInfinityOperad p) (x₀ y : O _⦋0⦌) (hx : p.app _ x₀ = finStarVertex 0)
    (hy : p.app _ y = finStarVertex 1) : ∃ e : O _⦋1⦌, O.δ 1 e = x₀ ∧ O.δ 0 e = y :=
  exists_edge_of_homSpace (nonempty_of_trivialFibrations (h x₀ y hx hy)).some

/-- Non-instance: `N(Disc Bool) ⟶ N(Fin∗)`, with a colour but no nullary operation, is not
unital, although its underlying ∞-category (a point) has an initial object. -/
theorem not_isUnitalInfinityOperad_boolOver : ¬ IsUnitalInfinityOperad boolOver := by
  intro h
  obtain ⟨e, h1, h0⟩ := exists_nullary_of_isUnitalInfinityOperad h
    (ComposableArrows.mk₀ (Discrete.mk false)) (ComposableArrows.mk₀ (Discrete.mk true))
    (ULift.ext _ _ (ComposableArrows.ext₀ rfl)) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  have k := Discrete.eq_of_hom (e.map' 0 1)
  have k1 := congrArg (fun a : ComposableArrows (Discrete Bool) 0 => (a.obj 0).as) h1
  have k0 := congrArg (fun a : ComposableArrows (Discrete Bool) 0 => (a.obj 0).as) h0
  exact absurd (k1.symm.trans (k.trans k0)) Bool.false_ne_true

/-- Instance: the colourless ∞-operad `{⟨0⟩}` is unital (vacuously: it has no colour). -/
theorem isUnitalInfinityOperad_zeroSub : IsUnitalInfinityOperad zeroSub.{u}.ι :=
  fun _ y _ hy => absurd ((obj_zero_eq hy).symm.trans (y.2 0)) Nat.one_ne_zero

/-- Non-instance: `Triv^⊗` is not unital (HA Example 2.3.1.3): it has no nullary operation. -/
theorem not_isUnitalInfinityOperad_trivSub : ¬ IsUnitalInfinityOperad trivSub.{u}.ι := by
  intro h
  let x₀ : (trivSub.{u} : SSet.{u}) _⦋0⦌ :=
    ⟨finStarVertex 0, mem_trivSub_of_arrows _ fun a b hab => absurd hab (by
      fin_cases a; fin_cases b; decide)⟩
  let y : (trivSub.{u} : SSet.{u}) _⦋0⦌ :=
    ⟨finStarVertex 1, mem_trivSub_of_arrows _ fun a b hab => absurd hab (by
      fin_cases a; fin_cases b; decide)⟩
  obtain ⟨e, h1, h0⟩ := exists_nullary_of_isUnitalInfinityOperad h x₀ y rfl rfl
  exact not_inert_zero_one _ (obj_eq_of_δ (i := 1) (congrArg Subtype.val h1))
    (obj_eq_of_δ (i := 0) (congrArg Subtype.val h0)) ((mem_trivSub_one _).1 e.2)

/-- Instance: the colourless ∞-operad `{⟨0⟩}` is a unital ∞-operad (the unitality condition holds
vacuously: it has no colour). -/
theorem isInfinityOperadUnital_zeroSub : IsInfinityOperadUnital zeroSub.{u}.ι :=
  ⟨isInfinityOperad_zeroSub, isUnitalInfinityOperad_zeroSub⟩

/-- Non-instance: the trivial ∞-operad `Triv^⊗` is an ∞-operad that is not unital
(HA Example 2.3.1.3). -/
theorem not_isInfinityOperadUnital_trivSub : ¬ IsInfinityOperadUnital trivSub.{u}.ι :=
  fun h => not_isUnitalInfinityOperad_trivSub h.2

/-- Near miss: the vertex `⟨1⟩` on `Δ[0]` satisfies the unitality condition, vacuously, since
no vertex lies over `⟨0⟩`. -/
theorem isUnitalInfinityOperad_const_one :
    IsUnitalInfinityOperad (const (finStarVertex 1) : (Δ[0] : SSet.{u}) ⟶ finPointedNerve.{u}) :=
  fun _ _ hx _ => absurd (obj_zero_eq hx) Nat.one_ne_zero

/-- Non-instance: the vertex `⟨1⟩` on `Δ[0]` is not a unital ∞-operad: it is not an ∞-operad,
since an ∞-operad has a vertex over `⟨0⟩` (the Segal condition for `n = 0`). -/
theorem not_isInfinityOperadUnital_const_one :
    ¬ IsInfinityOperadUnital
      (const (finStarVertex 1) : (Δ[0] : SSet.{u}) ⟶ finPointedNerve.{u}) := by
  rintro ⟨h, -⟩
  obtain ⟨x, -, hx, -⟩ := h.2.2.2 0 Fin.elim0 fun i => i.elim0
  exact absurd (obj_zero_eq hx) Nat.one_ne_zero

/-- Characterisation: a unital ∞-operad has a vertex `X₀` over `⟨0⟩`, and `Map(X₀, Y)` is
contractible for every `Y` over `⟨1⟩`. -/
theorem exists_zero_of_isInfinityOperadUnital {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    (h : IsInfinityOperadUnital p) : ∃ x₀ : O _⦋0⦌, p.app _ x₀ = finStarVertex 0 ∧
      ∀ y : O _⦋0⦌, p.app _ y = finStarVertex 1 → trivialFibrations (toUnit (homSpace O x₀ y)) := by
  obtain ⟨x₀, -, hx₀, -⟩ := h.1.2.2.2 0 Fin.elim0 fun i => i.elim0
  exact ⟨x₀, hx₀, fun y hy => h.2 x₀ y hx₀ hy⟩

/-- A unital ∞-operad is its own unitalization via the identity. -/
theorem isUnitalization_id (O : InfinityOperad.{u}) (h : IsUnitalInfinityOperad O.proj) :
    InfinityOperad.IsUnitalization (𝟙 O.toSSet) := by
  refine ⟨⟨Category.id_comp _, fun e he => he⟩, h, fun C => ?_⟩
  intros
  refine ⟨𝟙 _, ?_, isCategoricalEquivalence_id _⟩
  rw [Category.id_comp]
  conv_lhs => rw [← Category.comp_id (Subcomplex.ι _)]
  congr 1
  apply pullback.hom_ext <;> simp

/-- Non-instance: the identity of `O^⊗` is a unitalization exactly when `O^⊗` is unital. -/
theorem isUnitalization_id_iff (O : InfinityOperad.{u}) :
    InfinityOperad.IsUnitalization (𝟙 O.toSSet) ↔ IsUnitalInfinityOperad O.proj :=
  ⟨fun ⟨_, h, _⟩ => h, isUnitalization_id O⟩

section Postcomp

/-- A vertex of `Fun_S(A, C)` names a functor over `S`. -/
theorem toHom_comp {A C S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- The family of functors `C ⊗ Fun_S(C, T) ⟶ T` lies over `S`. -/
theorem uncurry_fst_ι {C : SSet.{u}} (p : C ⟶ finPointedNerve.{u})
    (T : (finPointedNerve.{u}).Subcomplex) :
    uncurry (pullback.fst _ _ : relativeFunctorSpace p T.ι ⟶ _) ≫ T.ι = fst _ _ ≫ p := by
  have e : (const (SSet.yonedaEquiv (curry (fst C Δ[0] ≫ p))) : Δ[0] ⟶ _) =
      curry (fst C Δ[0] ≫ p) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [← uncurry_natural_right, pullback.condition,
    congrArg ((pullback.snd _ _ : relativeFunctorSpace p T.ι ⟶ _) ≫ ·) e, uncurry_natural_left,
    uncurry_curry, whiskerLeft_fst_assoc]

/-- The inclusion `{⟨0⟩} ⊆ Triv^⊗`. -/
def incl : (zeroSub.{u} : SSet.{u}) ⟶ trivSub.{u} := Subcomplex.homOfLE zeroSub_le_trivSub

/-- `incl` lies over `N(Fin∗)`. -/
theorem incl_ι : incl ≫ trivSub.ι = zeroSub.{u}.ι := rfl

variable (C : InfinityOperad.{u})

/-- Postcomposition `Fun_{N(Fin∗)}(C^⊗, {⟨0⟩}) ⟶ Fun_{N(Fin∗)}(C^⊗, Triv^⊗)`. -/
def postcomp : relativeFunctorSpace C.proj zeroSub.{u}.ι ⟶ relativeFunctorSpace C.proj trivSub.ι :=
  pullback.map _ _ _ _ ((ihom C.toSSet).map incl) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, ← Functor.map_comp, incl_ι])
    (by simp only [Category.comp_id, Category.id_comp])

/-- `postcomp` on underlying functors. -/
theorem postcomp_fst : postcomp C ≫ pullback.fst _ _ ≫ (ihom C.toSSet).map trivSub.ι =
    pullback.fst _ _ ≫ (ihom C.toSSet).map zeroSub.ι := by
  rw [postcomp, pullback.lift_fst_assoc, Category.assoc, ← Functor.map_comp, incl_ι]

/-- Every simplex of `C^⊗ ⊗ Fun_{N(Fin∗)}(C^⊗, Triv^⊗)` lies over `{⟨0⟩}`. -/
def OverZero : Prop :=
  ∀ n (z : (C.toSSet ⊗ relativeFunctorSpace C.proj trivSub.{u}.ι).obj n),
    (fst _ _ ≫ C.proj).app n z ∈ zeroSub.obj n

variable {C} in
/-- Under `OverZero`, the inverse of `postcomp`. -/
def back (H : OverZero C) :
    relativeFunctorSpace C.proj trivSub.{u}.ι ⟶ relativeFunctorSpace C.proj zeroSub.ι :=
  pullback.lift (curry (Subcomplex.lift (uncurry (pullback.fst _ _) ≫ trivSub.ι) (by
      rw [uncurry_fst_ι]
      rintro n _ ⟨z, rfl⟩
      exact H n z))) (pullback.snd _ _) (by
    rw [← curry_natural_right, Subcomplex.lift_ι, ← uncurry_natural_right, curry_uncurry,
      pullback.condition])

variable {C} in
/-- `back` on underlying functors. -/
theorem back_fst (H : OverZero C) : back H ≫ pullback.fst _ _ ≫ (ihom C.toSSet).map zeroSub.{u}.ι =
    pullback.fst _ _ ≫ (ihom C.toSSet).map trivSub.ι := by
  rw [back, pullback.lift_fst_assoc, ← curry_natural_right, Subcomplex.lift_ι,
    ← uncurry_natural_right, curry_uncurry]

variable {C} in
/-- Under `OverZero`, postcomposition with `incl` is an isomorphism. -/
theorem isIso_postcomp (H : OverZero C) : IsIso (postcomp C) := by
  refine ⟨back H, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [← cancel_mono ((ihom C.toSSet).map zeroSub.ι), Category.assoc, Category.assoc,
        back_fst, postcomp_fst, Category.id_comp]
    · rw [Category.assoc, back, pullback.lift_snd, postcomp, pullback.lift_snd,
        Category.comp_id, Category.id_comp]
  · apply pullback.hom_ext
    · rw [← cancel_mono ((ihom C.toSSet).map trivSub.ι), Category.assoc, Category.assoc,
        postcomp_fst, back_fst, Category.id_comp]
    · rw [Category.assoc, postcomp, pullback.lift_snd, Category.comp_id, back,
        pullback.lift_snd, Category.id_comp]

/-- In an ∞-operad with a colour, a vertex of `Fun(C^⊗, Triv^⊗)` would carry a nullary
operation to an inert arrow `⟨0⟩ → ⟨1⟩`. -/
theorem isEmpty_of_colour (hC : IsUnitalInfinityOperad C.proj) (y : C.toSSet _⦋0⦌)
    (hy : C.proj.app _ y = finStarVertex 1) :
    IsEmpty ((relativeFunctorSpace C.proj trivSub.{u}.ι) _⦋0⦌) := by
  obtain ⟨x₀, -, hx₀, -⟩ := C.isInfinityOperad.2.2.2 0 Fin.elim0 fun i => i.elim0
  obtain ⟨e, he1, he0⟩ := exists_nullary_of_isUnitalInfinityOperad hC x₀ y hx₀ hy
  refine ⟨fun v => ?_⟩
  have hv : trivSub.ι.app _ ((relativeFunctorSpace.toHom v).app _ e) = C.proj.app _ e :=
    congrArg (fun φ => φ.app _ e) (toHom_comp v)
  have hi := (mem_trivSub_one _).1 ((relativeFunctorSpace.toHom v).app _ e).2
  change FinPointed.inert (trivSub.ι.app _ ((relativeFunctorSpace.toHom v).app _ e)).down.hom
    at hi
  rw [hv] at hi
  refine not_inert_zero_one _ (obj_eq_of_δ (i := 1) ?_) (obj_eq_of_δ (i := 0) ?_) hi
  · exact (NatTrans.naturality_apply C.proj (SimplexCategory.δ 1).op e).symm.trans
      ((congrArg (C.proj.app _) he1).trans hx₀)
  · exact (NatTrans.naturality_apply C.proj (SimplexCategory.δ 0).op e).symm.trans
      ((congrArg (C.proj.app _) he0).trans hy)

/-- In an ∞-operad without colours every vertex lies over `⟨0⟩`. -/
theorem obj_zero_of_noColour (hC : ¬ ∃ y : C.toSSet _⦋0⦌, C.proj.app _ y = finStarVertex 1)
    (z : C.toSSet _⦋0⦌) : (C.proj.app _ z).down.obj 0 = FinPointed.of 0 := by
  by_contra hm
  let g : finPointedNerve.{u} _⦋1⦌ := finStarEdge (FinPointed.proj
    ((C.proj.app _ z).down.obj 0) ⟨0, Nat.pos_of_ne_zero hm⟩)
  obtain ⟨e, -, he, -⟩ := C.isInfinityOperad.2.1 z g (inert_proj _ _)
    (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  refine hC ⟨C.toSSet.δ 0 e, ?_⟩
  rw [SimplicialObject.δ, NatTrans.naturality_apply, he]
  exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- `OverZero` for an ∞-operad without colours. -/
theorem overZero_of_noColour (hC : ¬ ∃ y : C.toSSet _⦋0⦌, C.proj.app _ y = finStarVertex 1) :
    OverZero C := by
  intro n z i
  have := obj_zero_of_noColour C hC (C.toSSet.map (SimplexCategory.const ⦋0⦌ n.unop i).op z.1)
  rwa [NatTrans.naturality_apply] at this

/-- `OverZero` when `Fun(C^⊗, Triv^⊗)` has no vertex. -/
theorem overZero_of_isEmpty (h : IsEmpty ((relativeFunctorSpace C.proj trivSub.{u}.ι) _⦋0⦌)) :
    OverZero C := fun n z =>
  (h.false ((relativeFunctorSpace C.proj trivSub.ι).map
    (SimplexCategory.const ⦋0⦌ n.unop 0).op z.2)).elim

/-- When every edge of `S` is coCartesian, `Alg_C(S)` is all of `Fun_{N(Fin∗)}(C^⊗, S)`. -/
theorem operadAlgebras_eq_top (S : (finPointedNerve.{u}).Subcomplex)
    (hS : ∀ e : (S : SSet.{u}) _⦋1⦌, IsCocartesianEdge S.ι e) :
    operadAlgebras C.proj S.ι = ⊤ := by
  refine eq_top_iff.2 (le_sSup fun v _ e he => ⟨?_, hS _⟩)
  rw [show S.ι.app _ ((relativeFunctorSpace.toHom v).app _ e) = C.proj.app _ e from
    congrArg (fun φ => φ.app _ e) (toHom_comp v)]
  exact he.1

/-- Proposition (HA Proposition 2.3.1.11 for `O = Triv`): the inclusion `{⟨0⟩} ⊆ Triv^⊗` of the
pointed-objects ∞-operad of the non-unital `Triv^⊗` exhibits it as a unitalization of `Triv^⊗`. -/
theorem isUnitalization_incl :
    InfinityOperad.IsUnitalization (O₀ := zeroOperad.{u}) (O := trivOperad.{u}) incl := by
  refine ⟨⟨incl_ι, fun e he => ⟨he.1, isCocartesianEdge_trivSub _⟩⟩,
    isUnitalInfinityOperad_zeroSub, fun C hC => ?_⟩
  have hP : IsIso (postcomp C) := by
    by_cases hcol : ∃ y : C.toSSet _⦋0⦌, C.proj.app _ y = finStarVertex 1
    · obtain ⟨y, hy⟩ := hcol
      exact isIso_postcomp (overZero_of_isEmpty C (isEmpty_of_colour C hC y hy))
    · exact isIso_postcomp (overZero_of_noColour C hcol)
  have hZ := operadAlgebras_eq_top C zeroSub isCocartesianEdge_zeroSub
  have hT := operadAlgebras_eq_top C trivSub isCocartesianEdge_trivSub
  have : IsIso (operadAlgebras C.proj zeroSub.{u}.ι).ι := by rw [hZ]; infer_instance
  have : IsIso (operadAlgebras C.proj trivSub.{u}.ι).ι := by rw [hT]; infer_instance
  let θ := Subcomplex.lift ((operadAlgebras C.proj zeroSub.ι).ι ≫ postcomp C)
    (show _ ≤ operadAlgebras C.proj trivSub.ι by rw [hT]; exact le_top)
  have : IsIso (θ ≫ (operadAlgebras C.proj trivSub.ι).ι) := by
    rw [Subcomplex.lift_ι]; infer_instance
  have : IsIso θ := IsIso.of_isIso_comp_right θ (operadAlgebras C.proj trivSub.ι).ι
  exact ⟨θ, Subcomplex.lift_ι _ _, isCategoricalEquivalence_of_isIso θ⟩

end Postcomp

/-- The source of every unitalization is unital. -/
theorem unitalization_source_isUnital {O : InfinityOperad.{u}}
    (v : InfinityOperad.Unitalization O) : IsUnitalInfinityOperad v.source.proj :=
  v.isUnitalization.2.1

/-- A unital ∞-operad has a unitalization, itself. -/
theorem nonempty_unitalization_of_isUnital (O : InfinityOperad.{u})
    (h : IsUnitalInfinityOperad O.proj) : Nonempty (InfinityOperad.Unitalization O) :=
  ⟨⟨O, 𝟙 _, isUnitalization_id O h⟩⟩

/-- The unitalization `{⟨0⟩} ⊆ Triv^⊗` of the trivial ∞-operad: its source is the ∞-operad of
pointed objects of `Triv^⊗`, which is colourless, and the map is not an equivalence (`Triv^⊗` is
not unital, `not_isUnitalInfinityOperad_trivSub`).
See more: Lurie, Higher Algebra, Proposition 2.3.1.11 (for `O^⊗ = Triv^⊗`). -/
def trivUnitalization : InfinityOperad.Unitalization trivOperad.{u} :=
  ⟨zeroOperad, incl, isUnitalization_incl⟩

end OperadUnitalSanity
