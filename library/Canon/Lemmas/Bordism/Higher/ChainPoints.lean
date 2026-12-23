import Canon.Geometry.Manifold.StructuredManifold.Site
import Canon.Lemmas.HigherCat.ExtendedSingularFiller
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Points of chains of cartesian spaces

A simplex of the nerve of the opposite of the category of cartesian spaces is a chain
`U_k → ⋯ → U₀` of smooth maps. A family of points of such a chain gives for every simplicial
operator `θ` into `[k]` a singular simplex, on the extended simplex, of the space `U_(θ 0)`,
compatibly with the operators and with the maps of the chain. The chains with a family of points
form a simplicial set over the nerve. As cartesian spaces are contractible, the projection lifts
against all monomorphisms, so it has a section and any two sections are homotopic over the
nerve: this is how a value at a point of the parameters is attached, naturally in the simplicial
operators, to structures on families over cartesian spaces.

## Main definitions and results

* `CartesianSpace.pointedChains`: the chains with a family of points, and
  `CartesianSpace.pointedChainsProj`: the projection to the nerve.
* `CartesianSpace.rlp_pointedChainsProj`: the projection lifts against monomorphisms.
* `CartesianSpace.exists_section_pointedChainsProj`: it has a section.
* `CartesianSpace.exists_chainPoint`: so there are singular simplices in the first spaces of
  the chains, natural in the simplicial operators.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

namespace CartesianSpace

/-- The smooth map `U_j → U_i` of a chain of cartesian spaces, as a continuous map. -/
noncomputable def chainMap {k : ℕ} (c : ComposableArrows CartesianSpaceᵒᵖ k) {i j : Fin (k + 1)} (h : i ≤ j) :
    C((c.obj j).unop.carrier, (c.obj i).unop.carrier) :=
  ⟨(c.map (homOfLE h)).unop, (c.map (homOfLE h)).unop.contMDiff.continuous⟩

/-- The maps of a chain compose. -/
theorem chainMap_comp {k : ℕ} (c : ComposableArrows CartesianSpaceᵒᵖ k) {i j l : Fin (k + 1)}
    (h : i ≤ j) (h' : j ≤ l) :
    (chainMap c h).comp (chainMap c h') = chainMap c (h.trans h') := by
  refine ContinuousMap.ext fun x => ?_
  have e : (c.map (homOfLE h)) ≫ c.map (homOfLE h') = c.map (homOfLE (h.trans h')) :=
    (c.map_comp (homOfLE h) (homOfLE h')).symm
  exact congrArg (fun f => f.unop x) e

/-- The map from a space of a chain to itself is the identity. -/
theorem chainMap_self {k : ℕ} (c : ComposableArrows CartesianSpaceᵒᵖ k) (i : Fin (k + 1)) :
    chainMap c (le_refl i) = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun x => ?_
  have e : c.map (homOfLE (le_refl i)) = 𝟙 _ := c.map_id i
  exact congrArg (fun f => f.unop x) e

/-- A family of points of a chain `U_k → ⋯ → U₀` of cartesian spaces: for every simplicial
operator `θ` into `[k]` a simplex of `U_(θ 0)`, such that the simplex of `ψ ≫ θ`, pushed forward
to `U_(θ 0)`, is the simplex of `θ` restricted along `ψ`. -/
def ChainPoints {k : SimplexCategory} (c : ComposableArrows CartesianSpaceᵒᵖ k.len) : Type :=
  {u : ∀ (m : SimplexCategory) (θ : m ⟶ k),
      C(ExtSimplex m.len, (c.obj (θ.toOrderHom 0)).unop.carrier) //
    ∀ (m l : SimplexCategory) (θ : m ⟶ k) (ψ : l ⟶ m),
      (chainMap c (θ.toOrderHom.monotone (Fin.zero_le (ψ.toOrderHom 0)))).comp (u l (ψ ≫ θ)) =
        (u m θ).comp (extSimplexMap ψ)}

/-- The simplex of an operator in a family of points. -/
def ChainPoints.point {k : SimplexCategory} {c : ComposableArrows CartesianSpaceᵒᵖ k.len}
    (u : ChainPoints c) (m : SimplexCategory) (θ : m ⟶ k) :
    C(ExtSimplex m.len, (c.obj (θ.toOrderHom 0)).unop.carrier) :=
  u.1 m θ

/-- The simplices of a family of points are compatible with the operators. -/
theorem ChainPoints.natural {k : SimplexCategory} {c : ComposableArrows CartesianSpaceᵒᵖ k.len}
    (u : ChainPoints c) (m l : SimplexCategory) (θ : m ⟶ k) (ψ : l ⟶ m) :
    (chainMap c (θ.toOrderHom.monotone (Fin.zero_le (ψ.toOrderHom 0)))).comp
        (u.point l (ψ ≫ θ)) = (u.point m θ).comp (extSimplexMap ψ) :=
  u.2 m l θ ψ

/-- A family of points is determined by its simplices. -/
@[ext]
theorem ChainPoints.ext {k : SimplexCategory} {c : ComposableArrows CartesianSpaceᵒᵖ k.len}
    {u v : ChainPoints c} (h : u.point = v.point) : u = v :=
  Subtype.ext h

/-- A family of points restricts along a simplicial operator. -/
def ChainPoints.restrict {k k' : SimplexCategoryᵒᵖ} (φ : k ⟶ k')
    {c : (nerve CartesianSpaceᵒᵖ).obj k} (u : ChainPoints (k := k.unop) c) :
    ChainPoints (k := k'.unop) ((nerve CartesianSpaceᵒᵖ).map φ c) :=
  ⟨fun m θ => u.point m (θ ≫ φ.unop), fun m l θ ψ => u.natural m l (θ ≫ φ.unop) ψ⟩

/-- The chains of cartesian spaces with a family of points, as a simplicial set. -/
noncomputable def pointedChains : SSet.{0} where
  obj k := Σ c : (nerve CartesianSpaceᵒᵖ).obj k, ChainPoints (k := k.unop) c
  map φ := ↾fun p => ⟨(nerve CartesianSpaceᵒᵖ).map φ p.1, p.2.restrict φ⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => by with_unfolding_all rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => by with_unfolding_all rfl

/-- The projection from the pointed chains to the nerve. -/
noncomputable def pointedChainsProj : pointedChains ⟶ nerve CartesianSpaceᵒᵖ where
  app k := ↾fun p => p.1
  naturality k k' φ := by
    ext p
    rfl

/-- The simplices of the space of parameters are homotopically trivial. -/
theorem subsingleton_homotopyGroup_carrier (U : CartesianSpace) (n : ℕ) (x : U.carrier) :
    Subsingleton (HomotopyGroup.Pi n U.carrier x) := by
  obtain ⟨φ⟩ := U.diffeomorphic
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun f g => Quotient.sound ?_⟩
  refine ⟨⟨⟨⟨fun q => φ.symm ((1 - (q.1 : ℝ)) • φ (f.1 q.2) + (q.1 : ℝ) • φ (g.1 q.2)), ?_⟩,
    fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩
  · have h1 := φ.symm.continuous
    have h2 := φ.continuous
    fun_prop
  · simp
  · simp
  · change φ.symm ((1 - (t : ℝ)) • φ (f.1 y) + (t : ℝ) • φ (g.1 y)) = f.1 y
    rw [f.2 y hy, g.2 y hy, ← add_smul, sub_add_cancel, one_smul, φ.symm_apply_apply]

/-- The family of points of a pointed chain whose chain is the given one. -/
noncomputable def pointsAt {k : SimplexCategoryᵒᵖ} (p : pointedChains.obj k)
    (c : (nerve CartesianSpaceᵒᵖ).obj k) (h : p.1 = c) : ChainPoints (k := k.unop) c :=
  h ▸ p.2

/-- A pointed chain is its chain with its family of points. -/
theorem mk_pointsAt {k : SimplexCategoryᵒᵖ} (p : pointedChains.obj k)
    (c : (nerve CartesianSpaceᵒᵖ).obj k) (h : p.1 = c) : ⟨c, pointsAt p c h⟩ = p := by
  subst h
  rfl

/-- The families of points at the given chains restrict like the pointed chains. -/
theorem pointsAt_restrict {k k' : SimplexCategoryᵒᵖ} (φ : k ⟶ k') (p : pointedChains.obj k)
    (q : pointedChains.obj k') (hq : pointedChains.map φ p = q)
    (c : (nerve CartesianSpaceᵒᵖ).obj k) (h : p.1 = c)
    (h' : q.1 = (nerve CartesianSpaceᵒᵖ).map φ c) :
    pointsAt q _ h' = (pointsAt p c h).restrict φ := by
  subst hq h
  rfl

/-- Boundary data of a pointed simplex extend over the simplex: every chain whose faces have
families of points, compatibly, has a family of points extending them. -/
theorem exists_pointedChains_filler (n : ℕ) (f : (∂Δ[n] : SSet.{0}) ⟶ pointedChains)
    (c : ComposableArrows CartesianSpaceᵒᵖ n)
    (hc : f ≫ pointedChainsProj = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm c) :
    ∃ g : Δ[n] ⟶ pointedChains,
      ∂Δ[n].ι ≫ g = f ∧ g ≫ pointedChainsProj = SSet.yonedaEquiv.symm c := by
  classical
  let N := nerve CartesianSpaceᵒᵖ
  let bd : ∀ {m : SimplexCategory} (φ : m ⟶ ⦋n⦌), ¬Function.Surjective φ.toOrderHom →
      pointedChains.obj (op m) := fun {m} φ h =>
    f.app (op m) ⟨SSet.stdSimplex.objEquiv.symm φ, h⟩
  have hbd : ∀ {m : SimplexCategory} (φ : m ⟶ ⦋n⦌) (h : ¬Function.Surjective φ.toOrderHom),
      (bd φ h).1 = N.map φ.op c := fun {m} φ h =>
    congrArg (fun t => t.app (op m) ⟨SSet.stdSimplex.objEquiv.symm φ, h⟩) hc
  let fam : ∀ {m : SimplexCategory} (φ : m ⟶ ⦋n⦌), ¬Function.Surjective φ.toOrderHom →
      ChainPoints (k := m) (N.map φ.op c) := fun {m} φ h => pointsAt (bd φ h) _ (hbd φ h)
  -- the prescribed points
  let u : ∀ {m : SimplexCategory} (φ : m ⟶ ⦋n⦌), ¬Function.Surjective φ.toOrderHom →
      C(ExtSimplex m.len, (c.obj (φ.toOrderHom 0)).unop.carrier) := fun {m} φ h =>
    (fam φ h).point m (𝟙 m)
  have hns : ∀ {m l : SimplexCategory} (φ : m ⟶ ⦋n⦌) (ψ : l ⟶ m),
      ¬Function.Surjective φ.toOrderHom → ¬Function.Surjective (ψ ≫ φ).toOrderHom :=
    fun φ ψ h hs => h (Function.Surjective.of_comp
      (f := φ.toOrderHom) (g := ψ.toOrderHom) hs)
  have hfam : ∀ {m l : SimplexCategory} (φ : m ⟶ ⦋n⦌) (ψ : l ⟶ m)
      (h : ¬Function.Surjective φ.toOrderHom),
      fam (ψ ≫ φ) (hns φ ψ h) = (fam φ h).restrict ψ.op := fun {m l} φ ψ h =>
    pointsAt_restrict ψ.op (bd φ h) (bd (ψ ≫ φ) (hns φ ψ h))
      (congrArg (fun t => t ⟨SSet.stdSimplex.objEquiv.symm φ, h⟩) (f.naturality ψ.op)).symm
      (N.map φ.op c) (hbd φ h) (hbd (ψ ≫ φ) (hns φ ψ h))
  have hu : ∀ {m l : SimplexCategory} (φ : m ⟶ ⦋n⦌) (ψ : l ⟶ m)
      (h : ¬Function.Surjective φ.toOrderHom),
      (chainMap c (φ.toOrderHom.monotone (Fin.zero_le (ψ.toOrderHom 0)))).comp
          (u (ψ ≫ φ) (hns φ ψ h)) = (u φ h).comp (extSimplexMap ψ) := fun {m l} φ ψ h => by
    have e : u (ψ ≫ φ) (hns φ ψ h) = (fam φ h).point l (ψ ≫ 𝟙 m) :=
      (congrArg (fun F : ChainPoints (k := l) (N.map (ψ ≫ φ).op c) => F.point l (𝟙 l))
        (hfam φ ψ h)).trans rfl
    rw [e]
    exact (fam φ h).natural m l (𝟙 m) ψ
  -- the values of the points in the first space of the chain
  let V : ∀ {m : SimplexCategory} (φ : m ⟶ ⦋n⦌), ¬Function.Surjective φ.toOrderHom →
      C(ExtSimplex m.len, (c.obj 0).unop.carrier) := fun φ h =>
    (chainMap c (Fin.zero_le (φ.toOrderHom 0))).comp (u φ h)
  have hV : ∀ {m l : SimplexCategory} (φ : m ⟶ ⦋n⦌) (ψ : l ⟶ m)
      (h : ¬Function.Surjective φ.toOrderHom),
      V (ψ ≫ φ) (hns φ ψ h) = (V φ h).comp (extSimplexMap ψ) := fun {m l} φ ψ h =>
    ContinuousMap.ext fun z =>
      (congrArg (fun t : C((c.obj ((ψ ≫ φ).toOrderHom 0)).unop.carrier,
          (c.obj 0).unop.carrier) => t (u (ψ ≫ φ) (hns φ ψ h) z))
        (chainMap_comp c (Fin.zero_le (φ.toOrderHom 0))
          (φ.toOrderHom.monotone (Fin.zero_le (ψ.toOrderHom 0))))).symm.trans
      (congrArg (chainMap c (Fin.zero_le (φ.toOrderHom 0))) (DFunLike.congr_fun (hu φ ψ h) z))
  -- the filler
  obtain ⟨τ, hτ⟩ : ∃ τ : C(ExtSimplex n, (c.obj 0).unop.carrier),
      ∀ {m : SimplexCategory} (φ : m ⟶ ⦋n⦌) (h : ¬Function.Surjective φ.toOrderHom),
        τ.comp (extSimplexMap φ) = V φ h := by
    cases n with
    | zero =>
      obtain ⟨x⟩ : Nonempty (c.obj 0).unop.carrier :=
        (c.obj 0).unop.diffeomorphic.elim fun φ => ⟨φ.symm 0⟩
      refine ⟨ContinuousMap.const _ x, fun {m} φ h => absurd ?_ h⟩
      intro y
      exact ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
    | succ l =>
      have hδ : ∀ j : Fin (l + 2),
          ¬Function.Surjective (SimplexCategory.δ (n := l) j).toOrderHom := fun j hs => by
        obtain ⟨i, hi⟩ := hs j
        exact Fin.succAbove_ne j i hi
      let σ : Fin (l + 2) → C(ExtSimplex l, (c.obj 0).unop.carrier) := fun j => V _ (hδ j)
      have key : ∀ (j k : Fin (l + 2)) (y : ExtSimplex (l + 1)), j < k →
          y.1 j = 0 → y.1 k = 0 →
          σ j (ExtSimplex.faceProj j y) = σ k (ExtSimplex.faceProj k y) := by
        intro j k y hjk hyj hyk
        obtain _ | p := l
        · exfalso
          obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 1 := by
            constructor <;> ext <;> simp only [Fin.lt_def, Fin.val_zero, Fin.val_one] at * <;>
              omega
          have h := y.2
          rw [Fin.sum_univ_two, hyj, hyk] at h
          norm_num at h
        · have hu' := ExtSimplex.map_faceProj j y hyj
          have hu0 : (ExtSimplex.faceProj j y).1 (k.pred (Fin.ne_zero_of_lt hjk)) = 0 := by
            have := ExtSimplex.map_succAbove_val_succAbove j (ExtSimplex.faceProj j y)
              (k.pred (Fin.ne_zero_of_lt hjk))
            rw [hu', Fin.succAbove_pred_of_lt j k hjk] at this
            rw [← this, hyk]
          have hw := ExtSimplex.map_faceProj _ _ hu0
          set w := ExtSimplex.faceProj (k.pred (Fin.ne_zero_of_lt hjk)) (ExtSimplex.faceProj j y)
          have hk' : ExtSimplex.faceProj k y =
              ExtSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove w := by
            rw [← ExtSimplex.faceProj_map k
              (ExtSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove w),
              map_succAbove_map_succAbove j k hjk w, hw, hu']
          rw [hk', ← hw]
          have e := SimplexCategory.δ_comp_δ' (n := p) (i := j.castPred (Fin.ne_last_of_lt hjk))
            (j := k) (by simpa using hjk)
          have e1 := hV (SimplexCategory.δ j) (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk)))
            (hδ j)
          have e2 := hV (SimplexCategory.δ k)
            (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk))) (hδ k)
          refine (congrArg (fun t : C(ExtSimplex p, (c.obj 0).unop.carrier) => t w) e1).symm.trans
            (Eq.trans ?_ (congrArg (fun t : C(ExtSimplex p, (c.obj 0).unop.carrier) => t w) e2))
          exact congrArg (fun t : C(ExtSimplex p, (c.obj 0).unop.carrier) => t w)
            (by congr 1; exact e.symm)
      obtain ⟨τ, hτ⟩ := ExtSimplex.exists_boundary_filler
        (subsingleton_homotopyGroup_carrier (c.obj 0).unop) σ fun j k y hj hk => by
          rcases lt_trichotomy j k with h | rfl | h
          · exact key j k y h hj hk
          · rfl
          · exact (key k j y h hk hj).symm
      refine ⟨τ, fun {m} φ h => ?_⟩
      obtain ⟨j, ψ, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective φ h
      refine Eq.trans ?_ (hV (SimplexCategory.δ j) ψ (hδ j)).symm
      rw [extSimplexMap_comp, ← ContinuousMap.comp_assoc]
      refine congrArg (fun t : C(ExtSimplex l, (c.obj 0).unop.carrier) => t.comp _) ?_
      exact ContinuousMap.ext fun z => hτ j z
  -- the family of points
  let pt : ∀ {m : SimplexCategory} (φ : m ⟶ ⦋n⦌),
      C(ExtSimplex m.len, (c.obj (φ.toOrderHom 0)).unop.carrier) := fun {m} φ =>
    if h : Function.Surjective φ.toOrderHom then
      (chainMap c (i := φ.toOrderHom 0) (j := 0) (by
        obtain ⟨i, hi⟩ := h 0
        exact hi ▸ φ.toOrderHom.monotone (Fin.zero_le i))).comp (τ.comp (extSimplexMap φ))
    else u φ h
  let F : ChainPoints (k := ⦋n⦌) c :=
    ⟨fun m φ => pt φ, fun m l φ ψ => by
        refine ContinuousMap.ext fun z => ?_
        by_cases h : Function.Surjective φ.toOrderHom
        · obtain ⟨i, hi⟩ := h 0
          have hφ : φ.toOrderHom 0 ≤ 0 := hi ▸ φ.toOrderHom.monotone (Fin.zero_le i)
          have e : extSimplexMap (ψ ≫ φ) z = extSimplexMap φ (extSimplexMap ψ z) :=
            DFunLike.congr_fun (extSimplexMap_comp ψ φ) z
          have hr : (pt φ) (extSimplexMap ψ z) =
              chainMap c hφ (τ (extSimplexMap (ψ ≫ φ) z)) := by
            simp only [pt, dif_pos h]
            exact (congrArg (fun y => chainMap c hφ (τ y)) e).symm
          refine Eq.trans ?_ hr.symm
          by_cases h' : Function.Surjective (ψ ≫ φ).toOrderHom
          · simp only [pt, dif_pos h']
            exact DFunLike.congr_fun (chainMap_comp c
              (φ.toOrderHom.monotone (Fin.zero_le (ψ.toOrderHom 0))) _) _
          · simp only [pt, dif_neg h']
            refine Eq.trans ?_ (congrArg (chainMap c hφ) (DFunLike.congr_fun (hτ _ h') z)).symm
            exact (DFunLike.congr_fun (chainMap_comp c hφ (Fin.zero_le _)) _).symm
        · have hr := DFunLike.congr_fun (hu φ ψ h) z
          simp only [pt, dif_neg h, dif_neg (hns φ ψ h)]
          exact hr⟩
  refine ⟨SSet.yonedaEquiv.symm (⟨c, F⟩ : pointedChains _⦋n⦌), ?_, ?_⟩
  · ext ⟨m⟩ ⟨s, hs⟩
    obtain ⟨φ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
    refine Eq.trans ?_ (mk_pointsAt (bd φ hs) _ (hbd φ hs))
    change (⟨N.map φ.op c, F.restrict φ.op⟩ : pointedChains.obj (op m)) = _
    refine congrArg (Sigma.mk (N.map φ.op c)) (ChainPoints.ext (funext fun l => funext fun ψ => ?_))
    change pt (ψ ≫ φ) = _
    simp only [pt, dif_neg (hns φ ψ hs)]
    exact (congrArg (fun G : ChainPoints (k := l) (N.map (ψ ≫ φ).op c) => G.point l (𝟙 l))
      (hfam φ ψ hs)).trans (by with_unfolding_all rfl)
  · exact SSet.yonedaEquiv_symm_comp _ _

open scoped SSet.modelCategoryQuillen

/-- The projection from the pointed chains lifts against all monomorphisms. -/
theorem rlp_pointedChainsProj :
    (MorphismProperty.monomorphisms SSet.{0}).rlp pointedChainsProj := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨l, h₁, h₂⟩ := exists_pointedChains_filler n f (SSet.yonedaEquiv g)
    (sq.w.trans (congrArg (∂Δ[n].ι ≫ ·) (SSet.yonedaEquiv.symm_apply_apply g).symm))
  exact ⟨⟨⟨l, h₁, h₂.trans (SSet.yonedaEquiv.symm_apply_apply g)⟩⟩⟩

/-- The chains of cartesian spaces carry families of points, naturally in the simplicial
operators: the projection from the pointed chains has a section. -/
theorem exists_section_pointedChainsProj :
    ∃ s : nerve CartesianSpaceᵒᵖ ⟶ pointedChains, s ≫ pointedChainsProj = 𝟙 _ := by
  let b : (⊥ : (nerve CartesianSpaceᵒᵖ).Subcomplex).toSSet ⟶ pointedChains :=
    SSet.Subcomplex.isInitialBot.to _
  have := rlp_pointedChainsProj (⊥ : (nerve CartesianSpaceᵒᵖ).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq b (⊥ : (nerve CartesianSpaceᵒᵖ).Subcomplex).ι pointedChainsProj (𝟙 _) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- The chains of cartesian spaces carry singular simplices in their first spaces, compatibly
with the simplicial operators and the maps of the chains. -/
theorem exists_chainPoint :
    ∃ u : ∀ (k : SimplexCategoryᵒᵖ) (c : (nerve CartesianSpaceᵒᵖ).obj k),
        C(ExtSimplex k.unop.len,
          ((c : ComposableArrows _ _).obj
            ((𝟙 k.unop : k.unop ⟶ k.unop).toOrderHom 0)).unop.carrier),
      ∀ (k k' : SimplexCategoryᵒᵖ) (θ : k ⟶ k') (c : (nerve CartesianSpaceᵒᵖ).obj k)
        (s : ExtSimplex k'.unop.len),
        chainMap (c : ComposableArrows _ _) (Fin.zero_le (θ.unop.toOrderHom 0))
            (u k' ((nerve CartesianSpaceᵒᵖ).map θ c) s) =
          u k c (extSimplexMap θ.unop s) := by
  obtain ⟨t, ht⟩ := exists_section_pointedChainsProj
  refine ⟨fun k c => (pointsAt (t.app k c) c
    (congrArg (fun f => f.app k c) ht)).point k.unop (𝟙 k.unop), fun k k' θ c s => ?_⟩
  have h := pointsAt_restrict θ (t.app k c) (t.app k' ((nerve CartesianSpaceᵒᵖ).map θ c))
    (congrArg (fun f => f c) (t.naturality θ)).symm c
    (congrArg (fun f => f.app k c) ht)
    (congrArg (fun f => f.app k' ((nerve CartesianSpaceᵒᵖ).map θ c)) ht)
  refine Eq.trans ?_ (DFunLike.congr_fun ((pointsAt (t.app k c) c
    (congrArg (fun f => f.app k c) ht)).natural k.unop k'.unop (𝟙 k.unop) θ.unop) s)
  refine congrArg (fun y => chainMap (c : ComposableArrows _ _)
    (Fin.zero_le (θ.unop.toOrderHom 0)) y) ?_
  refine (congrArg (fun F : ChainPoints (k := k'.unop) ((nerve CartesianSpaceᵒᵖ).map θ c) =>
    F.point k'.unop (𝟙 _) s) h).trans ?_
  with_unfolding_all rfl

end CartesianSpace
