import Canon.Lemmas.ComplementaryLemmas.ThetaSets.LocalGenerators
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Suspensions and representables ignore isomorphisms

Let the vertices of a `Θ`-set `X` be ordered along its cells. Then no `1`-cell of `X` but the
degenerate ones can be invertible, and a map from `J × B` to `X` does not depend on `J`, the
interval. So it is for the suspension of any `Θ`-set and for representables.
-/

open CategoryTheory Limits Opposite Simplicial

namespace ComplementaryLemmas.ThetaSets

variable {n : ℕ}

/-- `[0]` has no non-base point in `Δ[1]/∂Δ[1]`. -/
theorem isEmpty_nonbase_zero :
    IsEmpty (SimplexCategory.intervalModBoundary.obj (op ⦋0⦌)).obj.Nonbase := by
  refine ⟨fun ⟨x, hx⟩ => ?_⟩
  rcases x with _ | ⟨g, hg⟩
  · exact hx rfl
  · obtain ⟨a, ha⟩ := hg 0
    obtain ⟨b, hb⟩ := hg 1
    rw [Subsingleton.elim (α := Fin 1) a b] at ha
    exact absurd (ha.symm.trans hb) (by decide)

/-- The map from any shape to the point, as a map of `thetaOp n`. -/
def toPoint (n : ℕ) (Y : thetaOp n) : (Theta.cell n 0 n.zero_le).unop ⟶ Y :=
  match n, Y with
  | 0, _ => Discrete.eqToHom (Subsingleton.elim _ _)
  | n + 1, Y => (⟨(SimplexCategory.const Y.base.unop ⦋0⦌ 0).op,
      fun i _ _ => (isEmpty_nonbase_zero.false i).elim⟩ :
        Wreath.Hom (⟨op ⦋0⦌, fun _ => (Theta.cell n 0 n.zero_le).unop⟩ : Wreath _ (thetaOp n)) Y)

theorem toPoint_ext (n : ℕ) {Y : thetaOp n} (f g : (Theta.cell n 0 n.zero_le).unop ⟶ Y) : f = g :=
  match n, Y, f, g with
  | 0, _, ⟨⟨_⟩⟩, ⟨⟨_⟩⟩ => rfl
  | n + 1, Y, f, g => by
    refine Wreath.Hom.ext' (Quiver.Hom.unop_inj ?_)
      (fun i _ _ _ => (isEmpty_nonbase_zero.false i).elim)
    exact (SimplexCategory.eq_const_to_zero _).trans (SimplexCategory.eq_const_to_zero _).symm

/-- The chains of cells of one shape `V`. -/
def chainOf (V : Theta n) : SimplexCategory ⥤ Theta (n + 1) where
  obj m := op (⟨op m, fun _ => V.unop⟩ : Wreath _ (thetaOp n))
  map f := Quiver.Hom.op ⟨f.op, fun _ _ _ => 𝟙 _⟩
  map_id _ := Quiver.Hom.unop_inj
    (Wreath.Hom.ext' rfl fun _ _ _ _ => (eqToHom_refl V.unop rfl).symm)
  map_comp _ _ := Quiver.Hom.unop_inj
    (Wreath.Hom.ext' rfl fun _ _ _ _ => (Category.comp_id _).symm)

/-- The vertex `v` of `T`, as a map from a chain without cells. -/
def vertexMap (T : Theta (n + 1)) (V : Theta n) (v : Fin (T.toWreath.base.unop.len + 1)) :
    (chainOf V).obj ⦋0⦌ ⟶ T :=
  Quiver.Hom.op ⟨(SimplexCategory.const ⦋0⦌ _ v).op,
    fun _ j _ => (isEmpty_nonbase_zero.false j).elim⟩

/-- A map out of a product, on the restriction of a pair. -/
theorem map_app_prodMk {m : ℕ} {A B X : (Theta m)ᵒᵖ ⥤ Type} (F : A ⨯ B ⟶ X) {S T : (Theta m)ᵒᵖ}
    (φ : S ⟶ T) (a : A.obj S) (b : B.obj S) :
    X.map φ (F.app S (FunctorToTypes.prodMk a b)) =
      F.app T (FunctorToTypes.prodMk (A.map φ a) (B.map φ b)) := by
  rw [← NatTrans.naturality_apply]
  refine congrArg (F.app T) (FunctorToTypes.prod_ext' _ _ _ _ _ ?_ ?_)
  · rw [NatTrans.naturality_apply, FunctorToTypes.prodMk_fst, FunctorToTypes.prodMk_fst]
  · rw [NatTrans.naturality_apply, FunctorToTypes.prodMk_snd, FunctorToTypes.prodMk_snd]

section Chains

variable {V : Theta n} {B X : (Theta (n + 1))ᵒᵖ ⥤ Type} (F : freeIso n ⨯ B ⟶ X)

/-- The value of a map out of `J × B` on a chain of `m` cells. -/
noncomputable def onChain {m : ℕ} (f : Fin (m + 1) → Bool) (b : B.obj (op ((chainOf V).obj ⦋m⦌))) :
    X.obj (op ((chainOf V).obj ⦋m⦌)) :=
  F.app _ (FunctorToTypes.prodMk (show nerve (Codiscrete Bool) _⦋m⦌ from
    Codiscrete.equivFun.symm f) b)

theorem map_onChain {l m : ℕ} (θ : ⦋l⦌ ⟶ ⦋m⦌) (f : Fin (m + 1) → Bool)
    (b : B.obj (op ((chainOf V).obj ⦋m⦌))) : X.map ((chainOf V).map θ).op (onChain F f b) =
      onChain F (f ∘ θ.toOrderHom) (B.map ((chainOf V).map θ).op b) :=
  map_app_prodMk F _ _ _

theorem map_onChain_degenerate {l m : ℕ} {θ : ⦋l⦌ ⟶ ⦋m⦌} {σ : ⦋m⦌ ⟶ ⦋l⦌} (h : θ ≫ σ = 𝟙 _)
    (f : Fin (m + 1) → Bool) (b : B.obj (op ((chainOf V).obj ⦋l⦌))) :
    X.map ((chainOf V).map θ).op (onChain F f (B.map ((chainOf V).map σ).op b)) =
      onChain F (f ∘ θ.toOrderHom) b := by
  rw [map_onChain, ← Functor.map_comp_apply, ← op_comp, ← Functor.map_comp, h,
    CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The restriction of a value of `F` to a chain is the value on a chain. -/
theorem exists_map_app_prodMk {m : ℕ} {T : Theta (n + 1)} (φ : (chainOf V).obj ⦋m⦌ ⟶ T)
    (k : (freeIso n).obj (op T)) (b : B.obj (op T)) :
    ∃ f, X.map φ.op (F.app _ (FunctorToTypes.prodMk k b)) = onChain F f (B.map φ.op b) :=
  ⟨Codiscrete.equivFun (show nerve (Codiscrete Bool) _⦋m⦌ from (freeIso n).map φ.op k),
    (map_app_prodMk F φ.op k b).trans (congrArg (fun k => F.app _ (FunctorToTypes.prodMk k _))
      (Equiv.symm_apply_apply _ _).symm)⟩

variable {N : SimplexCategory} (π : X ⟶ (Theta.baseFunctor n).op ⋙ yoneda.obj N)

theorem app_map {S T : Theta (n + 1)} (φ : S ⟶ T) (x : X.obj (op T)) :
    π.app (op S) (X.map φ.op x) = (Theta.baseFunctor n).map φ ≫ π.app (op T) x :=
  NatTrans.naturality_apply π φ.op x

/-- At a vertex, the value does not depend on `J`. -/
theorem app_onChain_vertex (f f' : Fin 1 → Bool) (b : B.obj (op ((chainOf V).obj ⦋0⦌))) :
    π.app _ (onChain F f b) = π.app _ (onChain F f' b) := by
  have key : ∀ f f' : Fin 1 → Bool, (π.app _ (onChain F f b)).toOrderHom 0 ≤
      (π.app _ (onChain F f' b)).toOrderHom 0 := by
    intro f f'
    have h0 := congrArg (fun x => (π.app _ x).toOrderHom 0) (map_onChain_degenerate F
      (SimplexCategory.δ_comp_σ_self (i := (0 : Fin 1))) ![f 0, f' 0] b)
    have h1 := congrArg (fun x => (π.app _ x).toOrderHom 0) (map_onChain_degenerate F
      (SimplexCategory.δ_comp_σ_succ (i := (0 : Fin 1))) ![f 0, f' 0] b)
    have hf : ![f 0, f' 0] ∘ (SimplexCategory.δ (1 : Fin 2)).toOrderHom = f := by
      funext i
      rw [Subsingleton.elim (α := Fin 1) i 0]
      rfl
    have hf' : ![f 0, f' 0] ∘ (SimplexCategory.δ (0 : Fin 2)).toOrderHom = f' := by
      funext i
      rw [Subsingleton.elim (α := Fin 1) i 0]
      rfl
    rw [← hf, ← hf']
    refine le_of_eq_of_le h1.symm (le_of_le_of_eq ?_ h0)
    dsimp only
    rw [app_map, app_map]
    exact (π.app _ (onChain F ![f 0, f' 0] (B.map ((chainOf V).map
      (SimplexCategory.σ 0)).op b))).toOrderHom.monotone (Fin.zero_le (1 : Fin 2))
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  rw [Subsingleton.elim (α := Fin 1) i 0]
  exact le_antisymm (key f f') (key f' f)

/-- On vertices, a map from `J × B` to `X` does not depend on `J`. -/
theorem app_app_prodMk {T : Theta (n + 1)} (k k' : (freeIso n).obj (op T)) (b : B.obj (op T)) :
    π.app _ (F.app _ (FunctorToTypes.prodMk k b)) =
      π.app _ (F.app _ (FunctorToTypes.prodMk k' b)) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v => ?_))
  obtain ⟨f, hf⟩ := exists_map_app_prodMk F (vertexMap T (Theta.cell n 0 n.zero_le) v) k b
  obtain ⟨f', hf'⟩ := exists_map_app_prodMk F (vertexMap T (Theta.cell n 0 n.zero_le) v) k' b
  have h := (congrArg (π.app _) hf).trans
    ((app_onChain_vertex F π f f' _).trans (congrArg (π.app _) hf').symm)
  rw [app_map, app_map] at h
  exact congrArg (fun g => g.toOrderHom 0) h

/-- On `1`-cells, a map from `J × B` to `X` does not depend on `J`, if two faces of a chain of two
`1`-cells of `X` agree when they have the same vertices. -/
theorem onChain_edge (hface : ∀ (y : X.obj (op ((chainOf V).obj ⦋2⦌))) (a a' : Fin 3),
      π.app _ (X.map ((chainOf V).map (SimplexCategory.δ a)).op y) =
        π.app _ (X.map ((chainOf V).map (SimplexCategory.δ a')).op y) →
      X.map ((chainOf V).map (SimplexCategory.δ a)).op y =
        X.map ((chainOf V).map (SimplexCategory.δ a')).op y)
    (f f' : Fin 2 → Bool) (b : B.obj (op ((chainOf V).obj ⦋1⦌))) :
    onChain F f b = onChain F f' b := by
  have hb : ∀ f f' : Fin 2 → Bool, π.app _ (onChain F f b) = π.app _ (onChain F f' b) :=
    fun f f' => app_app_prodMk F π _ _ b
  have h₁ : ∀ p q r : Bool, onChain F ![q, r] b = onChain F ![p, r] b := by
    intro p q r
    have h0 := map_onChain_degenerate F
      (SimplexCategory.δ_comp_σ_self (i := (0 : Fin 2))) ![p, q, r] b
    have h1 := map_onChain_degenerate F
      (SimplexCategory.δ_comp_σ_succ (i := (0 : Fin 2))) ![p, q, r] b
    have e0 : ![p, q, r] ∘ (SimplexCategory.δ (0 : Fin 3)).toOrderHom = ![q, r] := by
      funext i; fin_cases i <;> rfl
    have e1 : ![p, q, r] ∘ (SimplexCategory.δ (1 : Fin 3)).toOrderHom = ![p, r] := by
      funext i; fin_cases i <;> rfl
    rw [← e0, ← e1]
    exact h0.symm.trans ((hface _ _ _ (by rw [h0, h1]; exact hb _ _)).trans h1)
  have h₂ : ∀ p q r : Bool, onChain F ![p, q] b = onChain F ![p, r] b := by
    intro p q r
    have h0 := map_onChain_degenerate F
      (SimplexCategory.δ_comp_σ_self (i := (1 : Fin 2))) ![p, q, r] b
    have h1 := map_onChain_degenerate F
      (SimplexCategory.δ_comp_σ_succ (i := (1 : Fin 2))) ![p, q, r] b
    have e0 : ![p, q, r] ∘ (SimplexCategory.δ (1 : Fin 3)).toOrderHom = ![p, r] := by
      funext i; fin_cases i <;> rfl
    have e1 : ![p, q, r] ∘ (SimplexCategory.δ (2 : Fin 3)).toOrderHom = ![p, q] := by
      funext i; fin_cases i <;> rfl
    rw [← e0, ← e1]
    exact h1.symm.trans ((hface _ _ _ (by rw [h0, h1]; exact hb _ _)).trans h0)
  have e : ∀ f : Fin 2 → Bool, f = ![f 0, f 1] := fun f => by funext i; fin_cases i <;> rfl
  rw [e f, e f', h₁ (f' 0) (f 0) (f 1), h₂ (f' 0) (f 1) (f' 1)]

end Chains

/-- An edge that passes one given place and no other. -/
theorem exists_edge {m : SimplexCategory} (g : m ⟶ ⦋1⦌) (hg : Function.Surjective g.toOrderHom) :
    ∃ s : ⦋1⦌ ⟶ m, Function.Surjective (s ≫ g).toOrderHom ∧
      ∀ g' : m ⟶ ⦋1⦌, Function.Surjective (s ≫ g').toOrderHom → g' = g := by
  obtain ⟨a, ha, hmax⟩ := Set.exists_max_image {x | g.toOrderHom x = 0} id (Set.toFinite _) (hg 0)
  obtain ⟨c, hc, hmin⟩ := Set.exists_min_image {x | g.toOrderHom x = 1} id (Set.toFinite _) (hg 1)
  have hac : a ≤ c := by
    by_contra h
    have := g.toOrderHom.monotone (not_le.1 h).le
    rw [ha, hc] at this
    exact absurd this (by decide)
  refine ⟨SimplexCategory.mkOfLe a c hac, Fin.forall_fin_two.2 ⟨⟨0, ha⟩, ⟨1, hc⟩⟩, fun g' hg' => ?_⟩
  obtain ⟨x, hx⟩ := hg' 0
  obtain ⟨y, hy⟩ := hg' 1
  have hle : ∀ x : Fin 2, a ≤ (SimplexCategory.mkOfLe a c hac).toOrderHom x :=
    Fin.forall_fin_two.2 ⟨le_rfl, hac⟩
  have hge : ∀ x : Fin 2, (SimplexCategory.mkOfLe a c hac).toOrderHom x ≤ c :=
    Fin.forall_fin_two.2 ⟨hac, le_rfl⟩
  have h0 : g'.toOrderHom a = 0 :=
    le_antisymm ((g'.toOrderHom.monotone (hle x)).trans hx.le) (Fin.zero_le _)
  have h1 : g'.toOrderHom c = 1 :=
    le_antisymm (Fin.le_last _) (hy.ge.trans (g'.toOrderHom.monotone (hge y)))
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v => ?_))
  obtain hv | hv : g.toOrderHom v = 0 ∨ g.toOrderHom v = 1 :=
    (Fin.forall_fin_two (p := fun w => w = 0 ∨ w = 1)).2 ⟨Or.inl rfl, Or.inr rfl⟩ _
  · rw [hv]
    exact le_antisymm ((g'.toOrderHom.monotone (hmax v hv)).trans h0.le) (Fin.zero_le _)
  · rw [hv]
    exact le_antisymm (Fin.le_last _) (h1.ge.trans (g'.toOrderHom.monotone (hmin v hv)))

/-- Every place of a shape `T` is that of a cell in `T`. -/
theorem exists_shortEdge (T : Theta (n + 1))
    (j : (SimplexCategory.intervalModBoundary.obj T.toWreath.base).obj.Nonbase) :
    ∃ (e : (chainOf (op (T.toWreath.fiber j))).obj ⦋1⦌ ⟶ T)
      (k : (SimplexCategory.intervalModBoundary.obj (op ⦋1⦌)).obj.Nonbase) (hjk : _),
        (Theta.toWreathHom e).fiber j k hjk = 𝟙 (T.toWreath.fiber j) := by
  obtain ⟨_ | ⟨g, hg⟩, hj⟩ := j
  · exact absurd rfl hj
  · obtain ⟨s, hs, hu⟩ := exists_edge g hg
    have h : ∀ (j' : (SimplexCategory.intervalModBoundary.obj T.toWreath.base).obj.Nonbase)
        (k' : (SimplexCategory.intervalModBoundary.obj (op ⦋1⦌)).obj.Nonbase),
        (SimplexCategory.intervalModBoundary.map s.op).hom.toFun j'.1 = k'.1 →
          j' = ⟨some ⟨g, hg⟩, hj⟩ := by
      rintro ⟨_ | ⟨g', hg'⟩, hj'⟩ ⟨k', hk'⟩ h
      · exact absurd rfl hj'
      · have hs' : Function.Surjective (s ≫ g').toOrderHom := by
          by_contra hs'
          exact hk' (h.symm.trans (dif_neg hs'))
        obtain rfl := hu g' hs'
        rfl
    exact ⟨Quiver.Hom.op ⟨s.op, fun j' k' h' => eqToHom (congrArg T.toWreath.fiber (h j' k' h'))⟩,
      ⟨some ⟨s ≫ g, hs⟩, Option.some_ne_none _⟩, dif_pos hs, rfl⟩

/-- **A criterion**: `X` ignores isomorphisms if its cells have ordered vertices and are determined
by these and by the `1`-cells at their places, and if two faces of a chain of two `1`-cells with the
same vertices agree. -/
theorem ignoresIsos_of_base {X : (Theta (n + 1))ᵒᵖ ⥤ Type} {N : SimplexCategory}
    (π : X ⟶ (Theta.baseFunctor n).op ⋙ yoneda.obj N)
    (hext : ∀ (T : Theta (n + 1)) (x y : X.obj (op T)), π.app _ x = π.app _ y →
      (∀ (V : Theta n) (e : (chainOf V).obj ⦋1⦌ ⟶ T), X.map e.op x = X.map e.op y) → x = y)
    (hface : ∀ (V : Theta n) (y : X.obj (op ((chainOf V).obj ⦋2⦌))) (a a' : Fin 3),
      π.app _ (X.map ((chainOf V).map (SimplexCategory.δ a)).op y) =
        π.app _ (X.map ((chainOf V).map (SimplexCategory.δ a')).op y) →
      X.map ((chainOf V).map (SimplexCategory.δ a)).op y =
        X.map ((chainOf V).map (SimplexCategory.δ a')).op y) : IgnoresIsos X := by
  intro B F T k k' b
  refine hext T.unop _ _ (app_app_prodMk F π k k' b) fun V e => ?_
  obtain ⟨f, hf⟩ := exists_map_app_prodMk F e k b
  obtain ⟨f', hf'⟩ := exists_map_app_prodMk F e k' b
  exact hf.trans ((onChain_edge F π (hface V) f f' _).trans hf'.symm)

/-- A place that is passed in two steps is passed by the composite. -/
theorem passes_comp {K L M : SimplexCategoryᵒᵖ} {p : K ⟶ L} {q : L ⟶ M}
    {i : (SimplexCategory.intervalModBoundary.obj K).obj}
    {j : (SimplexCategory.intervalModBoundary.obj L).obj}
    {k : (SimplexCategory.intervalModBoundary.obj M).obj}
    (hij : (SimplexCategory.intervalModBoundary.map p).hom.toFun i = j)
    (hjk : (SimplexCategory.intervalModBoundary.map q).hom.toFun j = k) :
    (SimplexCategory.intervalModBoundary.map (p ≫ q)).hom.toFun i = k := by
  rw [Functor.map_comp, ← hjk, ← hij]
  rfl

/-- The place of a composite map of shapes, in two steps. -/
theorem fiber_comp {R S T : Theta (n + 1)} (φ : R ⟶ S) (g : S ⟶ T) {i j k} (hij : _) (hjk : _)
    (hik) : (Theta.toWreathHom (φ ≫ g)).fiber i k hik =
      (Theta.toWreathHom g).fiber i j hij ≫ (Theta.toWreathHom φ).fiber j k hjk := by
  obtain ⟨j, hj⟩ := j
  dsimp only at hij
  subst hij
  rfl

/-- The suspension of a `Θ`-set ignores isomorphisms. -/
theorem ignoresIsos_suspension (A : (Theta n)ᵒᵖ ⥤ Type) : IgnoresIsos (Theta.suspension A) := by
  refine ignoresIsos_of_base (N := ⦋1⦌)
    { app T := TypeCat.ofHom fun x : Theta.SuspensionCell A T.unop => x.base.unop }
    (fun T x y hb he => ?_) fun V y a a' h => ?_
  · change Theta.SuspensionCell A T at x y
    refine Theta.SuspensionCell.ext' (Quiver.Hom.unop_inj hb) fun i j h h' => ?_
    obtain ⟨e, k, hjk, hk⟩ := exists_shortEdge T j
    have key : ∀ {u u' : Theta.SuspensionCell A ((chainOf (op (T.toWreath.fiber j))).obj ⦋1⦌)},
        u = u' → ∀ i k h h', u.fiber i k h = u'.fiber i k h' := by
      rintro _ _ rfl _ _ _ _
      rfl
    have := (Theta.SuspensionCell.restrict_fiber e x h hjk (passes_comp h hjk)).symm.trans
      ((key (he _ e) i k _ _).trans
        (Theta.SuspensionCell.restrict_fiber e y h' hjk (passes_comp h' hjk)))
    rw [hk] at this
    exact (A.map_id_apply _ _).symm.trans (this.trans (A.map_id_apply _ _))
  · exact Theta.SuspensionCell.ext' (Quiver.Hom.unop_inj h) fun _ _ _ _ => rfl

/-- A map of shapes is determined by its vertices and by the `1`-cells at the places. -/
theorem hom_ext_edges {T U : Theta (n + 1)} {x y : T ⟶ U}
    (hb : (Theta.toWreathHom x).base = (Theta.toWreathHom y).base)
    (he : ∀ (V : Theta n) (e : (chainOf V).obj ⦋1⦌ ⟶ T), e ≫ x = e ≫ y) : x = y := by
  refine Quiver.Hom.unop_inj (Wreath.Hom.ext' hb fun i j h h' => ?_)
  obtain ⟨e, k, hjk, hk⟩ := exists_shortEdge T j
  have key : ∀ {u u' : (chainOf (op (T.toWreath.fiber j))).obj ⦋1⦌ ⟶ U}, u = u' →
      ∀ i k h h', (Theta.toWreathHom u).fiber i k h = (Theta.toWreathHom u').fiber i k h' := by
    rintro _ _ rfl _ _ _ _
    rfl
  have := (fiber_comp e x h hjk (passes_comp h hjk)).symm.trans
    ((key (he _ e) i k _ _).trans (fiber_comp e y h' hjk (passes_comp h' hjk)))
  rw [hk] at this
  exact (Category.comp_id _).symm.trans (this.trans (Category.comp_id _))

/-- A representable `Θ`-set ignores isomorphisms. -/
theorem ignoresIsos_yoneda (U : Theta (n + 1)) : IgnoresIsos (yoneda.obj U) :=
  ignoresIsos_of_base (N := (Theta.baseFunctor n).obj U)
    { app T := TypeCat.ofHom fun x : T.unop ⟶ U => (Theta.baseFunctor n).map x }
    (fun _ _ _ hb he => hom_ext_edges (Quiver.Hom.unop_inj hb) he)
    fun _ _ _ _ h => Quiver.Hom.unop_inj (Wreath.Hom.ext' (Quiver.Hom.unop_inj h)
      fun _ _ _ _ => rfl)

end ComplementaryLemmas.ThetaSets
